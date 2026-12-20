"""Compile only analytic links. No trees, downloads or numeric shard builds."""
import sys, subprocess as sp, hashlib
from pathlib import Path
root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root))
from build_local import CACHE, compile_modules, environment
from accept import run, validate_source

targets = {
    'M712.FixedCompare': 'M712Bridge.bridgeChord M712Bridge.bridgeTail M712Bridge.fixed_compare M712Bridge.weighted M712Bridge.small M712Bridge.large M712Bridge.exclude_segments',
    'SevenTransfer': 'SevenSlope.moments SevenSlope.direction SevenSlope.viaIntegers SevenSlope.hinge_minorant M714Work.height_identities M714Work.geometric M714Work.from_directions M715.wins_of_direction M715.assemble_directions',
    'M733.Sectors': 'M733Proof.cut_excludes M733Proof.triangle_pos M733Proof.row_bound M733Proof.rotate M733Proof.bisect M733Proof.retained M733Proof.from_sectors'
}

def main():
    env = environment()
    compile_modules(['SphereTasks.Batch733'],env)
    core = Path('witnesses/replay/ReplayCore.lean')
    out = CACHE/'ReplayCore.olean'
    sig = hashlib.sha256((root/core).read_bytes()+(CACHE/'SphereTasks/Batch733.sha256').read_bytes()).hexdigest()
    stamp = CACHE/'ReplayCore.sha256'
    if not out.exists() or not stamp.exists() or stamp.read_text()!=sig:
        validate_source((root/core).read_text(encoding='utf8'),str(core))
        sp.run(['lean','-o',str(out),str(core)],cwd=root,env=env,check=True)
        stamp.write_text(sig)
        for mod in ['M712.FixedCompare','SevenTransfer','M733.Cone']:
            (CACHE/'SphereWork'/mod.replace('.','/')).with_suffix('.sha256').unlink(missing_ok=True)
    mods = ['SphereWork.'+m for m in targets]
    compile_modules(mods,env)
    names = ['Sphere.'+n for group in targets.values() for n in group.split()]
    run('\n'.join(['import '+m for m in mods]+['#print axioms '+n for n in names])+'\n',env,names)
    print('Analytic links only:',len(names),'declarations')
if __name__=='__main__':main()
