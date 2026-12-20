"""Regenerate the untrusted list of CRT jobs. The checker uses no code from here."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from collections import Counter
from json import dumps
import sys
import exact as E
import rational as R

if not __debug__:
    raise RuntimeError("enable assertions")
def build():
    bands=[]
    run_block=R.block
    def collect(d,L,H,stat):
        jobs=[]
        def record(gap,left,right,cap,mods,stats):
            assert (d,L,H)==(gap,left,right)
            jobs.append(mods)
        R.test=record
        run_block(d,L,H,stat)
        k=0 if H==E.end else H.bit_length()
        assert k==0 or 2**k-1==H
        bands.append(dumps([d,k,jobs],separators=(',',':')))
    R.block=collect
    with redirect_stdout(StringIO()):
        R.run()
    return ('\n'.join(bands)+'\n').encode("ascii")

if __name__=='__main__':
    path=Path(__file__).with_name('bands.jsonl')
    b=build()
    if sys.argv[1:]==['--write'] and not path.exists():path.write_bytes(b)
    assert b==path.read_bytes().replace(b'\r\n',b'\n')
    print('MATCH: generated bands and all modulus lists',len(b.splitlines()))
