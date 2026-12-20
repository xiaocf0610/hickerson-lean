"""Build and audit the end-to-end theorem. Run bootstrap.py once first."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

import build_upstream as b
import check34 as c

formal = Path(__file__).resolve().parent
base = formal.parent
targets = ('Hickerson.Audit', 'Hickerson.PlanesAudit')
forbidden = re.compile(
    r'(?m)^\s*(?:(?:public|private|protected)\s+)?axiom\s+|'
    r'\b(?:sorryAx|sorry|admit|mkSorry|native_decide|unsafe|ofReduceBool|ofReduceNat|'
    r'reduceBool|reduceNat|skipKernelTC|trustCompiler)\b')

def sources():
    files = {}
    def visit(m):
        if m in files or not m.startswith('Hickerson.'):
            return
        file = c.findsrc(m)[1]
        files[m] = file
        for name in c.deps(file.read_text('utf8')):
            visit(name)
    for target in targets:
        visit(target)
    return files

def source_check():
    for root in b.roots:
        b.read(root)
    local = sources()
    origin = {m:b.src / b.rel(m).with_suffix('.lean') for m in b.deps}
    assert len(origin) == 798
    assert set(origin.values()) == {
        b.src / line.split('  ',1)[1] for line in (formal/'oai.sha256').read_text('utf8').splitlines()
        if line.split('  ',1)[1].startswith('OAI/')}
    for name, path in {**origin, **local}.items():
        data = path.read_text('utf8')
        if forbidden.search(data):
            code = re.sub(r'/-.*?-/|--[^\n]*', '', data, flags=re.S)
            found = forbidden.search(code)
            if found:
                raise ValueError(f"Review {name}: found {found[0]!r}")
    print(f'Scanned {len(local)} project modules and {len(origin)} upstream modules.',flush=True)
    return local, origin

def package_hashes():
    table = base/'SHA256SUMS'
    if not table.exists():
        return
    for row in table.read_text('utf8').splitlines():
        digest, name = row.split('  ',1)
        path = (base/name).resolve()
        assert path.is_relative_to(base)
        assert hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
    print('Package checksums verified.',flush=True)

def check_logs(local, origin):
    for name in origin:
        assert b.output(name).is_file(),name
        expected = hashlib.sha256(origin[name].read_bytes()).hexdigest()
        assert (b.logs/(name+'.ok')).read_text('utf8').strip()==expected, name
    for name in local:
        out = c.out(name)
        assert out.is_file() and out.with_suffix('.stamp').is_file(), name
        log = out.with_suffix('.log').read_text('utf8')
        if 'error:' in log or 'sorryAx' in log or 'declaration uses ' in log:
            raise ValueError(name)
    for m in targets:
        text = c.out(m).with_suffix('.log').read_text('utf8')
        print(text,flush=True)
        if m == 'Hickerson.Audit':
            assert 'Axiom audit passed for 26 declarations.' in text
        else:
            assert 'Matched 2549 checked BandCover theorems and 17819 jobs.' in text

def run(name, *args):
    cmd = [sys.executable,'-B','-X','utf8','-u',str(formal/name),*args]
    subprocess.run(cmd,cwd=base,check=True)

def arithmetic(local, jobs):
    """Warm the independent, expensive arithmetic batches after their shared imports."""
    run('check34.py','-j','1','Hickerson.ResidueSplitCore')
    batches = [m for m in local if m.startswith('Hickerson.ResidueData')]
    batches.sort(key=lambda m:local[m].stat().st_size,reverse=True)
    def check(m):
        run('check34.py','-j','1',m)
    with ThreadPoolExecutor(max_workers=jobs) as workers:
        list(workers.map(check,batches))

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=2,help='parallel upstream or arithmetic processes')
    parser.add_argument('--threads',type=int,default=1,help='Lean threads per local module')
    parser.add_argument('--force',action='store_true',help='recompile upstream and all target modules')
    parser.add_argument('--sources',action='store_true',help='only check versions, sources and hashes')
    args = parser.parse_args()
    if not __debug__ or min(args.jobs,args.threads)<1:
        raise RuntimeError("Use positive worker counts and Python without -O")
    package_hashes()
    run('bootstrap.py','--check-only')
    local, origin = source_check()
    run('assemble.py','--check')
    if args.sources:
        return
    force = ['--force'] if args.force else []
    run('build_upstream.py','-j',str(args.jobs),*force)
    if not args.force and args.jobs>1:
        arithmetic(local,args.jobs)
    run('check34.py','-j',str(args.threads),*force,*targets)
    check_logs(local,origin)
    run('residue/audit.py')
    run('planes/generate.py','--check')
    print('Completed the Lean build and certificate audits.',flush=True)

if __name__ == '__main__':
    main()
