"""Install the pinned mathlib into the isolated working directory.

Run once in a fresh extraction. Requires Git and an existing Lean 4.34.1
toolchain. Never resets or checks out over an existing working tree.
"""
import argparse
import os
import json
import subprocess

import build_upstream as b

REV = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
URL = 'https://github.com/leanprover-community/mathlib4.git'

def environment():
    env = os.environ.copy()
    env['PATH'] = str(b.bin) + os.pathsep + env['PATH']
    env['MATHLIB_CACHE_DIR'] = str(b.pkg / 'ml-cache')
    env['LEAN_NUM_THREADS'] = '2'
    env['GIT_CONFIG_COUNT'] = '2'
    env['GIT_CONFIG_KEY_0'] = 'core.autocrlf'
    env['GIT_CONFIG_VALUE_0'] = 'false'
    env['GIT_CONFIG_KEY_1'] = 'core.longpaths'
    env['GIT_CONFIG_VALUE_1'] = 'true'
    env.pop('LEAN_PATH', None)
    return env

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-only', action='store_true',
                        help='verify the local installation without network access')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without Python optimization")
    if not b.lean.is_file():
        raise FileNotFoundError('Set HICKERSON_LEAN_BIN to the directory containing Lean 4.34.1')
    env = environment()
    def git(*args):
        return subprocess.check_output(['git',*args],cwd=b.ml,env=env,text=True).strip()
    if not args.check_only and not (b.ml/'.git').exists():
        b.ml.mkdir(parents=True,exist_ok=True)
        if any(b.ml.iterdir()):
            raise RuntimeError(f'Choose a new HICKERSON_VENDOR. Directory is not empty: {b.ml}')
        git('init')
        git('remote','add','origin',URL)
        git('fetch','--depth=1','origin',REV)
        git('checkout','--detach',REV)
    b.validate_inputs()
    if git('status','--porcelain','--untracked-files=no'):
        raise RuntimeError('Tracked changes in mathlib, please use a clean installation.')
    if not args.check_only:
        lake = b.bin / ('lake.exe' if os.name == 'nt' else 'lake')
        subprocess.run([str(lake),'exe','cache','get'],cwd=b.ml,env=env,check=True)
    if not (b.ml/'.lake/build/lib/lean/Mathlib/Data/Nat/Factorial/Basic.olean').is_file():
        raise FileNotFoundError('mathlib cache missing')
    packages = json.loads((b.ml/'lake-manifest.json').read_bytes())['packages']
    for package in packages:
        dep = b.ml/'.lake/packages'/package['name']
        assert git('-C',str(dep),'rev-parse','HEAD')==package['rev'], dep
        assert not git('-C',str(dep),'status','--porcelain','--untracked-files=no'), dep
    print('Validated Lean, upstream source digests and mathlib revision', REV)
    print('Validated',len(packages),'mathlib dependencies at the manifest revisions.')

if __name__ == '__main__':
    main()
