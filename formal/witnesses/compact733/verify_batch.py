"""Compile just the M733 checker and audit the public equivalences."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from accept import audit, validate_source


def main(logs):
    version = (ROOT / 'lean-toolchain').read_text().strip().split(':v')[-1]
    lean = subprocess.check_output(['lean', '--version'], cwd=ROOT, text=True)
    if 'version ' + version + ',' not in lean:
        raise SystemExit('Expected Lean ' + version)
    print(lean.strip())
    with tempfile.TemporaryDirectory() as tmp:
        out = Path(tmp) / 'SphereTasks/Batch733.olean'
        out.parent.mkdir()
        env = dict(os.environ, LEAN_PATH=tmp)
        src = ROOT / 'SphereTasks/Batch733.lean'
        validate_source(src.read_text(encoding='utf8'), str(src))
        subprocess.run(['lean', '-j4', '-o', str(out), str(src.relative_to(ROOT))],
                       cwd=ROOT, env=env, check=True)
        r = subprocess.run(['lean', '-j4', 'witnesses/compact733/CheckBatch.lean'],
                           cwd=ROOT, env=env, stdout=subprocess.PIPE, encoding='utf8')
        print(r.stdout, end='')
        r.check_returncode()
        audit(r.stdout, ['Test733.both_rows'] + ['Sphere.M733.Batch.' + t for t in ('check_iff', 'check_dot_iff', 'check_affine_iff')])
        for log in logs:
            from batch import emit
            target = Path(tmp) / 'Sample.lean'
            rows = emit(log, target)
            start = time.perf_counter()
            subprocess.run(['lean', '-j1', str(target)], cwd=ROOT, env=env, check=True)
            print(log, rows, 'rows', round(time.perf_counter() - start, 3), 's', flush=True)


if __name__ == '__main__':
    main(sys.argv[1:])
