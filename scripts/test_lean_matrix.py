"""Run with python scripts/test_lean_matrix.py. Uses only Lean's core library."""
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess

import lean_matrix as matrix
from lean_matrix import build_local as b

def test():
    assert matrix.partition({'a':[], 'b':['a']}, {'a':1,'b':2}) == {}
    many = {str(i):[] for i in range(90)}
    assert len(matrix.partition(many,dict.fromkeys(many,1))) == 20
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        tool = b.HERE/'lean-toolchain'
        matrix.BASE = root
        matrix.LOG = root/'logs'
        b.HERE = root/'formal'
        b.HERE.mkdir()
        shutil.copy(tool,b.HERE)
        (b.HERE/'lake-manifest.json').write_text('{}')
        files = []
        for name, deps in [('Base',[]), ('A',['Base']), ('B',['Base']), ('Join',['A','B'])]:
            f = b.HERE/'SphereWork/M123'/(name+'.lean')
            f.parent.mkdir(parents=True,exist_ok=True)
            files.append(f.relative_to(root).as_posix())
            f.write_text(''.join('import SphereWork.M123.'+d+'\n' for d in deps)
                         +'theorem test'+name+' : True := by trivial\n')
        calls = []
        run = b.run_lean
        def trace(args, env):
            calls.append(Path(args[-1]).name)
            run(args,env)
        b.run_lean = trace
        for stage in ('common','0','1','final'):
            os.environ['LEAN_STAGE'] = stage
            b.CACHE = root/stage
            b.REQUIRED = set()
            env = dict(os.environ,LEAN_PATH=str(b.CACHE))
            matrix.execute({'test':files},env)
            if stage!='final':
                shutil.move(matrix.LOG/'shard',matrix.LOG/'incoming'/('sphere-'+stage))
            else:
                b.compile_modules(['SphereWork.M123.Join'],env)
                subprocess.run(['lean','-j4','--stdin'],cwd=b.HERE,env=env,check=True,
                               input='import SphereWork.M123.Join\n#print axioms testJoin\n',text=True)
        assert sorted(calls)==sorted(Path(f).name for f in files),calls
        (matrix.LOG/'incoming/sphere-0/SphereWork/M123/A.olean').write_bytes(b'bad')
        try:
            matrix.execute({'test':files},env)
        except SystemExit as e:
            assert 'Damaged' in str(e)
        else:
            raise AssertionError('bad artifact accepted')

if __name__=='__main__':
    test()
