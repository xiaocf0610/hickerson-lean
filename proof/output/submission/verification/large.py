"""Stand-alone verifier for the large range. Python integers, no project imports.

bands.jsonl contains suggestions only. The verifier derives coverage from scratch.
Each record is [length, endpoint_code, jobs]. A positive code k means 2**k-1,
and zero means the final endpoint 10**10000. Each job is a list of [p,e] pairs.
Run without -O. No external data files other than bands.jsonl are read.
"""
from array import array
from bisect import bisect_right, bisect_left
from collections import Counter
from functools import lru_cache
from json import loads
from math import gcd, prod, factorial, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without optimization")
D, N, LAST = 1024, 47000, 10**10000
START = 97528

def ceildiv(x,y):
    return -((-x)//y)

def primes_to(n):
    sieve=bytearray([1])*(n+1)
    sieve[0:2]=b'\0\0'
    for p in range(2,isqrt(n)+1):
        if sieve[p]:
            for t in range(p*p,n+1,p): sieve[t]=0
    return [p for p in range(2,n+1) if sieve[p]]

@lru_cache(None)
def log_ceiling(y):
    return (y**D-1).bit_length()

def bounds():
    primes=primes_to(N)
    ps=primes[:37]
    assert ps[-1]==157
    floors, heights = [0,0],[0,0]
    val={p:array('I',[0,0]) for p in ps}
    fact=1
    for u in range(2,N+1):
        fact*=u
        k=fact.bit_length()-1
        floors.append(k)
        j=max(0,k-14)
        y=fact>>j
        if (y<<j)!=fact: y+=1
        assert ((y-1)<<j)<fact<=y<<j
        heights.append(D*j+log_ceiling(y))
        for p in ps:
            total=val[p][-1]
            t=u
            while t%p==0:
                total+=1
                t//=p
            val[p].append(total)
    assert floors[-1]==661659>19*LAST.bit_length()
    x,y=val[2],val[3]
    def envelope(p,A,B):
        # Values below p are also checked. Failure there cannot be
        # compensated by any coefficient of the p-adic valuation.
        z=val[p]
        out=array('I',[1,1])
        c=1
        for i in range(2,N+1):
            gap=heights[i]-A*x[i]-B*y[i]
            if z[i]:
                c=max(c,ceildiv(gap,z[i]))
            assert gap<=c*z[i]
            out.append(c)
        return out
    c2,c3=envelope(2,0,0),envelope(3,D,0)
    planes={}
    for p in ps[2:]:
        options=[]
        for j in range(6):
            A=D+(c2[p-1]-D)*j//5
            B=max(0,max(ceildiv(heights[i]-A*x[i],y[i]) for i in range(3,p)))
            assert A>=0 and B>=0
            options.append((A,B,envelope(p,A,B)))
        planes[p]=options
    return primes, floors, val, c2,c3,planes

@lru_cache(maxsize=32000)
def power(p,e):
    return p**e

@lru_cache(maxsize=2048)
def lg3(H):
    # The initial estimate is immaterial. Test both adjacent powers.
    k=(H.bit_length()*6309)//10000
    while power(3,k)>H:k-=1
    while power(3,k+1)<=H:k+=1
    assert power(3,k)<=H<power(3,k+1)
    return k

def prove_cover(data,d,L,H,jobs,stats):
    primes, floors, val, c2,c3,planes=data
    def extend(z):
        return primes[bisect_right(primes,z)]-1
    f={p:val[p][d-1] for p in val}
    lo=D*d*((L-d+1).bit_length()-1)
    cap=bisect_right(floors,d*H.bit_length())-1
    M=extend(cap)
    assert 2<=cap<=M<N
    X,Y=H.bit_length()-1+f[2],lg3(H)+f[3]
    stats['pairs']+=X*(Y+1)
    stats['maxindex']=max(M,stats['maxindex'])
    rows=[]
    cuts={1,X+1}
    restrictions={}
    for job in jobs:
        pp=dict(job)
        assert job and len(job)==len(pp)
        product=1
        for p,e in job:
            assert type(p)==type(e)==int and p in val and 1<=e<=H.bit_length()
            q=power(p,e)
            assert q>d
            product*=q
        assert product>H
        a,b=(pp[2]+f[2] if 2 in pp else 1),(pp[3]+f[3] if 3 in pp else 0)
        if 1<a<=X: cuts.add(a)
        conditions=[]
        for p,e in job:
            if p<=3:continue
            # Trying to violate T_p>=e+f[p] forces a smaller index limit.
            if (p,e) not in restrictions:
                t=e+f[p]-1
                k=bisect_right(val[p],t,hi=cap+1)-1
                assert 2<=k<=cap
                R=extend(k)
                assert 2<=R<=M
                restrictions[p,e]=[(A,B,lo-1-C[R]*t) for A,B,C in planes[p]]
            conditions.append(restrictions[p,e])
        rows.append((a,b,conditions))
    # For each slice, the largest x gives the widest required y range
    # and the narrowest union of certified intervals.
    for cut in sorted(cuts)[1:]:
        x=cut-1
        stats['slices']+=1
        low=max(0,ceildiv(lo-D*x,c3[M]))
        high=min(x,Y)
        if c2[M]*x<lo or low>high:continue
        intervals=[]
        for a,b,tests in rows:
            if a>x or b>high:continue
            top=high
            for options in tests:
                end=-1
                for A,B,rhs in options:
                    free=rhs-A*x
                    if free>=0:end=max(end,free//B if B else high)
                top=min(top,end)
                if top<b:break
            if top>=b:intervals.append((b,top))
        first=low
        for left,right in sorted(intervals):
            if left<=first:first=max(first,right+1)
        assert first>high, ('uncovered',d,L.bit_length(),x,first)
    return M

def lift(a,p,e):
    # Independent inverse using cubing of the error mod p^e.
    k = min(e,160)
    x = pow(a,-1,power(p,k))
    while k < e:
        k = min(e,3*k)
        m = power(p,k)
        r = (1-(a%m)*x)%m
        x = (x*(1+r+(r*r)%m))%m
    assert 0 < x < power(p,e) and (a*x)%power(p,e)==1
    return x


def carry_search(d,L,H,mods):
    """Use mixed radix U,V. Maintain the carry instead of dividing per x."""
    qs = [power(p,e) for p,e in mods]
    cut = len(qs)//2
    U, V = prod(qs[:cut]), prod(qs[cut:])
    assert L <= H < U*V
    X, B = [(0,0)], [0]
    for i,(p,e) in enumerate(mods):
        q = qs[i]
        t = (U*V)//q
        inv = lift(t%q,p,e)
        if i < cut:
            # Partial CRT contribution is x + U*k. Adding another digit
            # has a carry of 0 or 1 in the low component x mod U.
            old = X
            X = list(old)
            c = t*inv
            for digit in range(1,d):
                k, b = divmod(c*digit,U)
                k %= V
                for x,a in old:
                    y, h = x+b, a+k
                    if y >= U:
                        y -= U
                        h += 1
                    X.append((y,h-V if h>=V else h))
        else:
            # Partial CRT contribution is U*b with 0 <= b < V.
            old = B
            B = list(old)
            c = (V//q)*inv
            for digit in range(1,d):
                shift = c*digit%V
                B.extend((y-V if y>=V else y) for x in old if (y:=x+shift)>=0)
    assert len(X) == d**cut and len(B) == d**(len(qs)-cut)
    B.sort()
    B = B + [b+V for b in B]
    low, lowpart = divmod(L,U)
    high, highpart = divmod(H,U)
    seen = []
    for x,k in X:
        t0 = low + (x < lowpart)
        t1 = high - (x > highpart)
        if t0 > t1:
            continue
        assert 0 <= t0 <= t1 < V
        a = V-k
        i = bisect_left(B,a+t0)
        while i<len(B) and B[i]<=a+t1:
            n = x + U*(B[i]-a)
            assert L <= n <= H and all(n%q < d for q in qs)
            seen.append(n)
            i += 1
    assert len(seen)==len(set(seen))
    return seen



def self_test():
    for d,mods in [(2,[(2,3),(3,2)]),(3,[(5,1),(2,2),(7,1)]),
                   (4,[(7,1),(11,1),(13,1),(5,1)]),(19,[(23,1),(29,1)])]:
        qs=[p**e for p,e in mods]
        Q=prod(qs)
        for L,H in [(1,Q-1),(7,9),(Q//2,Q//2+1),(1,1),(Q-1,Q-1)]:
            direct=[i for i in range(L,H+1) if all(i%q<d for q in qs)]
            assert sorted(carry_search(d,L,H,mods))==direct

def remainder(n,d,M):
    w=prod(n-i for i in range(d))
    z=factorial(M)
    while (g:=gcd(w,z))>1:
        w//=g
    return w

def first_band_tests(data,jobs):
    """Check the worked example, then remove each list in turn."""
    L,H=START,2**18-1
    assert jobs==[[[2,9],[3,4],[5,2]],[[2,14],[3,3]],[[3,8],[2,9]]]
    primes,floors,val,c2,c3,planes=data
    assert (bisect_right(floors,36)-1,c2[16],c3[16])==(14,3747,5191)
    A,B,C=planes[5][0]
    assert (A,B,C[10])==(1024,1624,5251)
    assert A*13+B*7+C[10]==29931<32768
    assert prove_cover(data,2,L,H,jobs,Counter())==16
    results=[carry_search(2,L,H,job) for job in jobs]
    assert results==[[180225],[180225],[]] and remainder(180225,2,16)==89
    # A separate direct search also checks the three lists.
    for i,job in enumerate(jobs):
        qs=[p**e for p,e in job]
        assert [n for n in range(L,H+1) if all(n%q<2 for q in qs)]==results[i]
    print('First band matches',results,'cofactor 89')
    for i,xy in enumerate([(13,4),(17,3),(13,9)]):
        try:
            prove_cover(data,2,L,H,jobs[:i]+jobs[i+1:],Counter())
        except AssertionError as err:
            assert err.args==(('uncovered',2,L.bit_length(),*xy),)
            print('Missing list',i+1,'detected at',xy)
        else:
            raise ArithmeticError('incomplete certificate accepted')

def verify():
    self_test()
    assert remainder(9,2,3)==remainder(10,3,6)==remainder(16,2,5)==1
    assert remainder(512001,2,16)==43
    data=bounds()
    stats=Counter()
    seen=set()
    d,L=2,START
    with Path(__file__).with_name('bands.jsonl').open(encoding='ascii') as f:
        for line in f:
            gap,h,jobs=loads(line)
            assert type(h)==type(gap)==int and gap==d and 2<=d<=19
            assert 0<=h<=LAST.bit_length() and type(jobs)==list
            H=LAST if h==0 else (1<<h)-1
            assert L<=H<=LAST
            if d==2 and L==START:
                assert h==18
                first_band_tests(data,jobs)
            stats['bands']+=1
            M=prove_cover(data,d,L,H,jobs,stats)
            for job in jobs:
                k=len(job)
                stats['jobs']+=1
                stats['halves']+=d**(k//2)+d**(k-k//2)
                stats['maxpowers']=max(stats['maxpowers'],k)
                for n in carry_search(d,L,H,job):
                    r=remainder(n,d,M)
                    assert r>1,('unexcluded',d,hex(n))
                    stats['minresidue']=min(r,stats.get('minresidue',r))
                    stats['hits']+=1
                    seen.add((d,n))
            if H==LAST:
                print('through length',d,'bands',stats['bands'],'jobs',stats['jobs'],
                      'hits',stats['hits'],flush=True)
                d,L=d+1,START
            else:L=H+1
    assert (d,L)==(20,START)
    stats['distinct']=len(seen)
    print('CHECKED',dict(stats))
    assert stats==Counter(bands=2549,jobs=17819,halves=11627502,hits=8860,distinct=8859,
             minresidue=43,maxpowers=24,maxindex=45052,slices=10891,pairs=133451545190)
    print('PASS coverage and complete residue exclusion')

if __name__=='__main__':verify()
