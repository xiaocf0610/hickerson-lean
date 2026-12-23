"""Check the built endpoints and, on Linux, invoke the bundled Comparator.

Run after lake build Challenge Solution. This helper does not submit anything.
"""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = {'propext', 'Quot.sound', 'Classical.choice'}

def configuration():
    spec = json.loads((ROOT/'comparator.json').read_text('utf-8'))
    if set(spec) != {'theorem_names','challenge_module','solution_module','permitted_axioms'}:
        raise SystemExit('Unexpected Comparator settings')
    if spec['challenge_module'] != 'Challenge' or spec['solution_module'] != 'Solution':
        raise SystemExit('Unexpected module selection')
    if set(spec['permitted_axioms']) != AXIOMS:
        raise SystemExit('Unexpected axiom allowance')
    names = spec['theorem_names']
    if len(names) != 9 or len(set(names)) != len(names):
        raise SystemExit('Expected nine distinct declarations')
    if any(not re.fullmatch(r'Hickerson\.Registry\.[a-z0-9_]+', n) for n in names):
        raise SystemExit('Unexpected declaration name')
    return spec

def audit(spec):
    src = 'import Solution\n' + ''.join('#print axioms ' + n + '\n' for n in spec['theorem_names'])
    proc = subprocess.run(['lake','env','lean','--stdin'], input=src, cwd=ROOT,
                          text=True, encoding='utf-8', stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(proc.stdout, flush=True)
    proc.check_returncode()
    for name in spec['theorem_names']:
        pattern = r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]"
        reports = re.findall(pattern, proc.stdout)
        if len(reports) != 1 or set(s.strip() for s in reports[0].split(',')) - AXIOMS:
            raise SystemExit('Missing or unexpected axiom report for ' + name)
    print('All nine Solution declarations passed the standard axiom check.', flush=True)

def compare(spec):
    if sys.platform != 'linux' or not shutil.which('bwrap'):
        raise SystemExit('The sandboxed comparison needs Linux with bubblewrap.')
    prefix = Path(subprocess.check_output(['lean','--print-prefix'], cwd=ROOT, text=True).strip())
    checkers = {'nanoda':'nanoda_bin', 'con-ron':'con-ron'}
    for exe in ['lake','leanchecker','leanexport',*checkers.values()]:
        if not os.access(prefix/'bin'/exe, os.X_OK):
            raise SystemExit(f'Cannot execute {prefix}/bin/{exe}')
    spec['external_kernels'] = {k:[str(prefix/'bin'/v)] for k,v in checkers.items()}
    with tempfile.TemporaryDirectory(prefix='hickerson-') as work:
        check = Path(work)/'comparison.json'
        check.write_text(json.dumps(spec), encoding='utf-8')
        subprocess.run(['lake','comparator','--config',str(check)], cwd=ROOT, check=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--axioms-only', action='store_true', help='skip sandboxed kernel comparison')
    args = parser.parse_args()
    cfg = configuration()
    audit(cfg)
    if not args.axioms_only:
        compare(cfg)
