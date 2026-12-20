"""Independent numerical checks for Sections 2, 4, 5 and 6. Python 3.10+."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

base=Path(__file__).resolve().parent
root=base/'output/submission/verification'
if not __debug__:
    raise RuntimeError("Run without -O or -OO")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--regenerate',action='store_true',help='reconstruct all 2549 records in memory')
args=parser.parse_args()
raw=(root/'bands.jsonl').read_bytes()
if hashlib.sha256(raw).hexdigest()!='00db8af5ff7c9276f2517fb1c251cb6f8bd858e8299c07b83713b50b40807454':
    raise RuntimeError('Changed subdivision data')
rows=[json.loads(row) for row in raw.splitlines()]
assert len(rows)==2549
intervals=((2,2),(3,3),(4,4),(5,5),(6,14),(15,19))
expected=[(633,16489),(236,676),(105,151),(105,105),(945,398),(525,0)]
for (a,b),counts in zip(intervals,expected):
    jobs=[x[2] for x in rows if a<=x[0]<=b]
    assert (len(jobs),sum(map(len,jobs)))==counts
assert sum(d**(len(j)//2)+d**((len(j)+1)//2) for d,h,jobs in rows for j in jobs)==11627502
print("Data verified. Counts refer to the original, unsplit lists.",flush=True)
tasks=[('local','PASS local'),('bounds','PASS seven-term'),('small','PASS six windows'),
       ('large','PASS coverage')]
if args.regenerate: tasks.append(('make_plan','MATCH: generated bands'))
for name,mark in tasks:
    print('Checking',name,flush=True)
    r=subprocess.run([sys.executable,'-B','-X','utf8',name+'.py'],cwd=root,
                     check=True,stdout=subprocess.PIPE,encoding='utf8')
    last=r.stdout.strip().splitlines()[-1]
    if not last.startswith(mark): raise RuntimeError(last)
    print(last,flush=True)
print('All numerical checks passed.',flush=True)
