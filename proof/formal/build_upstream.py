"""Build only the exact upstream closure needed by the cyclic height estimate.

Run from the workspace root. Inputs are the pinned OAI source tree, the Lean
4.34.1 distribution and matching prebuilt mathlib at the locations below.
All proof files are compiled unchanged. No imports are replaced.
"""
import os, re, sys, argparse, time, subprocess, hashlib, json
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED

base = Path(__file__).resolve().parents[1]
pkg = Path(os.getenv('HICKERSON_VENDOR',base / 'tmp' / 'lean-install')).resolve()
bin = Path(os.getenv('HICKERSON_LEAN_BIN', pkg / 'lean-4.34.1-windows' / 'bin')).resolve()
lean = bin / ('lean.exe' if os.name == 'nt' else 'lean')
ml = pkg / 'ml'
snapshot = base / 'vendor' / 'oai' / 'lean'
src = snapshot if snapshot.is_dir() else pkg / 'oai' / 'lean'
dest = pkg / 'built'
mods = dest / 'lib' / 'lean'
logs = dest / 'logs'
roots = ['OAI.NumberTheory.Beal.' + m for m in
         ['Cyclic.Global','Cyclic.Local','Cyclic.LocalEstimate','Cyclic.Bridge','SpectralBound.Inequality']]
paths = [mods, ml / '.lake/build/lib/lean'] + [p / '.lake/build/lib/lean' for p in sorted((ml/'.lake/packages').glob('*')) if p.is_dir()]
env = os.environ.copy()
env['PATH'] = str(bin) + os.pathsep + env['PATH']
env['LEAN_PATH'] = os.pathsep.join(map(str, paths))
env['LEAN_NUM_THREADS'] = '2'
deps = {}
def rel(m): return Path(m.replace('.','/'))
def read(m):
    if m in deps: return
    p = src / rel(m).with_suffix('.lean')
    content=p.read_text('utf8')
    s=re.sub(r'/-.*?-/','',content, flags=re.S)
    imports=re.findall(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([\w.]+)',s,re.M)
    deps[m] = set(i for i in imports if i.startswith('OAI.'))
    for i in sorted(deps[m]): read(i)
def output(m): return mods / rel(m).with_suffix('.olean')

def compile_one(m, force):
    out = output(m)
    inp = src / rel(m).with_suffix('.lean')
    out.parent.mkdir(parents=True,exist_ok=True)
    log = logs / (m + '.log')
    ok = logs / (m + '.ok')
    sha = hashlib.sha256(inp.read_bytes()).hexdigest()
    if not force and out.exists() and ok.exists() and ok.read_text().strip()==sha and all(output(d).stat().st_mtime_ns <= out.stat().st_mtime_ns for d in deps[m]):
        return 'cached'
    ok.unlink(missing_ok=True)
    cmd = [str(lean),'-j','2','-DautoImplicit=false','-o',str(out),str(inp.relative_to(src))]
    with log.open('wb') as errors:
        rc=subprocess.run(cmd,cwd=src,env=env,stdout=errors,stderr=subprocess.STDOUT).returncode
    if rc or not out.exists():
        print('ERROR',m,rc,log.read_text('utf8',errors='replace')[-650:],flush=True)
        return 'failed'
    ok.write_text(sha+'\n')
    return 'built'

def validate_inputs():
    if not __debug__:
        raise RuntimeError("Run Python without -O")
    version = subprocess.check_output([str(lean), '--version'], env=env, text=True)
    assert 'version 4.34.1,' in version and '5045d0056413266e57c625dcd7c365b10e377c52' in version, version
    print(version.strip())
    for line in (base/'formal/oai.sha256').read_text('utf8').splitlines():
        expected, name = line.split('  ', 1)
        assert hashlib.sha256((src/name).read_bytes()).hexdigest()==expected, name
    assert (src/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1'
    assert (ml/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.34.1'
    rev=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()
    assert rev=='d13f23b723b8a846827a245b89c10fc7d3f11612',rev
    return rev

def main():
    p=argparse.ArgumentParser()
    p.add_argument('-j','--jobs',type=int,default=2)
    p.add_argument('--force', action='store_true')
    args=p.parse_args()
    rev=validate_inputs()
    for m in roots: read(m)
    for f in (mods,logs): f.mkdir(parents=True,exist_ok=True)
    print('Modules',len(deps),'jobs',args.jobs,'mathlib',rev,flush=True)
    (dest/'graph.json').write_text(json.dumps({m:sorted(v) for m,v in deps.items()},indent=2))
    pending=list(deps)
    done=set()
    fail=set()
    running={}
    start=time.monotonic()
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or running:
            size=args.jobs
            control=dest/'workers.txt'
            if control.exists():
                size=max(1,min(args.jobs,int(control.read_text().strip() or '1')))
            for m in pending[:]:
                if len(running)>=size:break
                if deps[m]<=done:
                    pending.remove(m)
                    running[pool.submit(compile_one,m,args.force)]=m
            if not running:break
            ready,_=wait(running,return_when=FIRST_COMPLETED)
            for ft in ready:
                m=running.pop(ft)
                status=ft.result()
                if status=='failed':
                    fail.add(m)
                else:
                    done.add(m)
                    if status!='cached' or len(done)%50==0:
                        print('%d/%d %.1fs %s %s'%(len(done),len(deps),time.monotonic()-start,status,m),flush=True)
            if len(fail)>=6:
                break
    print('Verified',len(done),'failed',len(fail),'pending',len(pending),flush=True)
    if done!=set(deps): sys.exit(1)
if __name__=='__main__': main()
