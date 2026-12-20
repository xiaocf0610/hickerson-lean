"""Optional Lean kernel replay for selected modules, starting from their imports.

Use after verify.py. The supplied module names must be fully qualified.
The default checks the entry points sequentially to limit peak memory use.
"""
import argparse
import os
import re
import subprocess

import check34 as c

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('modules',nargs='*',default=[
        'Hickerson.Reduction','Hickerson.PointGlobal','Hickerson.Hexagonal',
        'Hickerson.External','Hickerson.Final','Hickerson.Audit'])
    args = parser.parse_args()
    env = dict(c.env)
    env['LEAN_NUM_THREADS'] = '1'
    checker = c.bin / ('leanchecker.exe' if os.name == 'nt' else 'leanchecker')
    for name in args.modules:
        if not re.fullmatch(r'Hickerson\.[a-zA-Z0-9_]+',name):
            raise ValueError(name)
        output = c.out(name)
        if not output.is_file() or not output.with_suffix('.stamp').is_file():
            raise FileNotFoundError(name)
        print('Starting kernel replay from imports for', name, flush=True)
        result = subprocess.run([str(checker),'-v',name],env=env,
                                stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout.decode('utf8',errors='replace'),flush=True)
        result.check_returncode()
        if ('replaying '+name).encode() not in result.stdout:
            raise RuntimeError('Expected replay status for '+name)
        output.with_suffix('.replay').write_bytes(result.stdout)
    print('Replayed',len(args.modules),'module(s) successfully.',flush=True)

if __name__ == '__main__':
    main()
