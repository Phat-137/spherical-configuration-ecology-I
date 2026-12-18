"""Partition new Lean modules. Only the final runner can issue a receipt."""
import hashlib
import json
import os
import re
import shutil
from graphlib import TopologicalSorter
from pathlib import Path

import check_submission as gate
from check_submission import BASE, F, build_local, check, read

LOG = BASE / 'logs'


def partition(graph, sizes, limit=18):
    """Cut at the widest layer, factoring out all shared predecessors."""
    order = list(TopologicalSorter(graph).static_order())
    depths, levels = {}, {}
    for m in order:
        depths[m] = max((depths[x]+1 for x in graph[m]), default=0)
        levels.setdefault(depths[m], []).append(m)
    layer = max(levels.values(), key=lambda xs: (len(xs), sum(sizes[m] for m in xs)))
    if len(layer) < 2:
        return {}
    lanes = min(len(layer), limit)
    loads = [0]*lanes
    owners = {m:set() for m in order}
    for m in sorted(layer, key=lambda m: (-sizes[m], m)):
        i = min(range(lanes), key=lambda j:(loads[j], j))
        loads[i] += max(1, sizes[m])
        owners[m].add(str(i))
    for m in reversed(order):
        for dep in graph[m]:
            owners[dep].update(owners[m])
    groups = {str(i):[] for i in range(lanes)}
    groups.update(common=[], final=[])
    routes = {}
    for m in order:
        uses = owners[m]
        if uses:
            dest = next(iter(uses)) if len(uses)==1 else 'common'
        else:
            parents = {routes[d] for d in graph[m]} - {'common'}
            dest = next(iter(parents)) if len(parents)==1 else 'final'
        routes[m] = dest
        groups[dest].append(m)
    return groups


def layout(paths):
    nodes = {f[7:-5].replace('/', '.'):BASE/f for f in sorted(paths)}
    graph = {}
    for m, path in nodes.items():
        imports = re.findall(r'(?m)^import (Sphere(?:Work|Proofs)\.[\w.]+)', read(path))
        graph[m] = sorted(set(imports) & nodes.keys())
    return partition(graph, {m:p.stat().st_size for m,p in nodes.items()})


def plan():
    jobs = gate.stage(BASE.parent/'proposal', json.loads(read(F/'tasks.json'))['tasks'],
                      json.loads(read(BASE/'registry/partitions.json')))
    paths = [f for group in jobs.values() for f in group]
    groups = layout(paths)
    for f in paths:
        (BASE/f).unlink()
    lanes = [k for k in groups if k.isdigit()]
    print('New modules by runner:', {k:len(v) for k,v in groups.items()})
    with open(os.environ['GITHUB_OUTPUT'], 'a') as out:
        print('lanes='+json.dumps(lanes or ['single']), file=out)
        print('parallel='+str(bool(lanes)).lower(), file=out)
        print('common='+str(bool(groups.get('common'))).lower(), file=out)


def digest(p):
    with p.open('rb') as stream:
        h = hashlib.sha256()
        for block in iter(lambda:stream.read(1048576), b''):
            h.update(block)
        return h.hexdigest()


def transfer(folder, modules, save):
    # Only copy the exact scheduled files. Recompute transitive stamps in build_local.
    manifest = folder/'manifest.json'
    hashes = {} if save else json.loads(read(manifest))
    expected = set()
    for m in modules:
        stem = m.replace('.', '/')
        for suffix in ('.olean', '.sha256'):
            name = stem+suffix
            expected.add(name)
            src, dst = build_local.CACHE/name, folder/name
            if save:
                hashes[name] = digest(src)
            else:
                src, dst = dst, src
                check(digest(src)==hashes[name], 'Damaged matrix artifact: '+name)
                build_local.REQUIRED.add(m)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src,dst)
    check(set(hashes)==expected, 'Unexpected shard contents')
    if save:
        manifest.write_text(json.dumps(hashes,sort_keys=True))


def execute(jobs, env):
    groups = layout([f for group in jobs.values() for f in group])
    role = os.environ['LEAN_STAGE']
    check(role in groups, 'Unexpected matrix job')
    for key, mods in groups.items():
        if mods and key!=role and (key=='common' or (role=='final' and key.isdigit())):
            transfer(LOG/'incoming'/('sphere-'+key),mods,False)
    if role=='final':
        return
    build_local.compile_modules(groups[role],env)
    transfer(LOG/'shard',groups[role],True)


if __name__=='__main__':
    plan()
