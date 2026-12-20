"""Compile a target and its local transitive prerequisites in the 4.34.1 tree.

Example from the proof directory containing formal/
    python -B formal/check34.py Hickerson.Reduction

Any errors abort the build of a dependent module. A .stamp is issued only
after successful compilation. Neither proof statements nor proofs are patched.
"""
from pathlib import Path
import re, os, argparse, hashlib, time, sys, subprocess
from build_upstream import env as origin, bin, lean, mods

project = Path(__file__).resolve().parent
target = project / '.build34'
env = dict(origin)
env['LEAN_PATH'] = os.pathsep.join([str(target),env['LEAN_PATH']])
def rel(m): return Path(m.replace('.','/'))
def out(m): return target / rel(m).with_suffix('.olean')
def findsrc(m):
    for directory in (project,project/'upstream'):
        file=directory / rel(m).with_suffix('.lean')
        if file.is_file():return directory, file
    raise FileNotFoundError(m)
def deps(text):
    clean=re.sub(r'/-.*?-/','',text,flags=re.S)
    return re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)',clean,re.M)
def module(s):
    if s.endswith('.lean'):s=s[:-5]
    return s.replace('\\','/').removeprefix('formal/').removeprefix('upstream/').replace('/','.')
def checked(m):
    if m in seen:return
    if m.startswith('OAI.'):
        if not (mods / rel(m).with_suffix('.olean')).exists():raise FileNotFoundError(m)
        return
    if not m.startswith('Hickerson.'):return
    cwd, src = findsrc(m)
    txt=src.read_text('utf8')
    stamp=out(m).with_suffix('.stamp')
    imports=deps(txt)
    order=[]
    for i in imports:
        if i.startswith(('Hickerson.','OAI.')):
            checked(i)
            file=out(i) if i.startswith('Hickerson.') else mods / rel(i).with_suffix('.olean')
            order.append(str(file.stat().st_mtime_ns))
    digest=hashlib.sha256((txt+'\n'+' '.join(order)).encode()).hexdigest()
    seen.add(m)
    if not args.force and out(m).exists() and stamp.exists() and stamp.read_text()==digest:
        return
    out(m).parent.mkdir(exist_ok=True,parents=True)
    stamp.unlink(missing_ok=True)
    print('Building',m,time.strftime('%H:%M:%S'),flush=True)
    cmd=[str(lean),'-j',str(args.threads),'-o',str(out(m)),str(src.relative_to(cwd))]
    p=subprocess.run(cmd,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=out(m).with_suffix('.log')
    log.write_bytes(p.stdout)
    if p.stdout: print(p.stdout.decode('utf8',errors='replace')[-4500:],flush=True)
    if p.returncode: raise SystemExit(p.returncode)
    stamp.write_text(digest)
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('modules',nargs='+')
    p.add_argument('--force',action='store_true')
    p.add_argument('-j','--threads',type=int,default=2)
    args=p.parse_args()
    seen=set()
    for item in args.modules:
        name=module(item)
        assert name.startswith('Hickerson.'),name
        checked(name)
    print('Checked',len(seen),'local modules for',*args.modules,flush=True)
