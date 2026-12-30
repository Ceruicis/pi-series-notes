"""Repeat the independent and constructive checks in this directory.

The exported JSON files are read directly. Regeneration is tested on
temporary copies of the proof scripts and never overwrites the originals.
"""
from pathlib import Path
import sys,subprocess,os,shutil,json,tempfile
base=Path(__file__).resolve().parent
def run(folder,script,*args):
    print('---',script,*args,flush=True)
    subprocess.run([sys.executable,'-B',script,*args],cwd=folder,check=True,
                   env=dict(os.environ,PYTHONUTF8='1'))
def main():
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):
        raise SystemExit('Enable assertions by running without -O and PYTHONOPTIMIZE.')
    run(base,'read_certificates.py')
    if '--quick' in sys.argv:return
    with tempfile.TemporaryDirectory(prefix='pi2-proof-') as tmp:
        work=Path(tmp)
        for script in 'a6proof n6proof mgeometry mseries mproof ohorn osolve oproof emodel eproof gjmodel gjdata gjproof kproof t24proof from_surface'.split():
            shutil.copyfile(base/(script+'.py'),work/(script+'.py'))
        shutil.copyfile(base/'M_aux.json',work/'M_aux.json')
        shutil.copyfile(base/'O_target.json',work/'O_target.json')
        run(work,'osolve.py')
        def content(p):return json.loads((p/filename).read_text(encoding='utf8'))
        filename='O_horizontal.json'
        assert content(base)==content(work),filename
        for script in 'a6proof n6proof mproof oproof eproof gjproof kproof t24proof'.split():
            run(work,script+'.py','--export')
        for name in ['A','E','G','J','K_minus','M','N','O','T24a']:
            filename=name+'_certificate.json'
            assert content(base)==content(work),filename
        print('All sphere and residue certificates reproduced.',flush=True)
        run(work,'from_surface.py')
    run(base,'check_k_curve.py')
    if '--sphere' in sys.argv:return
    run(base,'linear_pair.py','--check')
    run(base,'mn_wz.py','--check')
    run(base,'mn2_wz.py','--check')
    run(base,'verify_mn_shift.py')
    run(base,'verify_T0.py')
    run(base,'verify_linear_shift.py')
    run(base,'verify_finite_pullbacks.py')
    run(base,'verify_elliptic_low.py')
    run(base,'verify_twins.py')
    print('All checks completed.',flush=True)
if __name__=='__main__':main()
