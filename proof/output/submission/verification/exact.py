"""Integral multiplicities: end-to-end exclusion for n=97528..10**10000.
Only Python integers. No stored data, floating point bounds, arrays of
residues in machine words, or truncation in the congruence search.
Run python -B exact.py (without -O).
"""
from array import array
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import factorial, prod, isqrt

assertions = __debug__
if not assertions: raise RuntimeError('Python assertions are mandatory')

D, limit = 1024, 47000
primes = [p for p in range(2,158) if all(p%i for i in range(2,isqrt(p)+1))]
end = 10**10000
def valuation(u,p):
    ans=0
    while u>=p:
        u//=p
        ans+=u
    return ans

def tables():
    # Upper log computed with 15 significant bits (one-sided rounding).
    logfloor[:]=[0,0]
    upper[:]=[0,0]
    coeff.clear()
    v.clear()
    z=1
    for u in range(2,limit+1):
        z*=u
        k=z.bit_length()-1
        logfloor.append(k)
        t=max(k-14,0)
        a=(z+(1<<t)-1)>>t
        upper.append(t*D+ceil_log(a))
    assert logfloor[-1] > 19*end.bit_length()
    for p in primes:
        v[p]=[valuation(u,p) for u in range(limit+1)]
    for p in primes:
        if p==2: pairs=[(0,0)]
        elif p==3: pairs=[(D,0)]
        else:
            ceiling=coeff[2][0][2][p-1]
            pairs=[]
            for j in range(6):
                a=D+(ceiling-D)*j//5
                b=max([0]+[up(upper[i]-a*v[2][i],v[3][i]) for i in range(3,p)])
                pairs.append((a,b))
        coeff[p]=[]
        for a,b in pairs:
            c=array('L',[1,1])
            best=1
            for i in range(2,limit+1):
                rest=upper[i]-a*v[2][i]-b*v[3][i]
                z=v[p][i]
                if rest>best*z:
                    assert z>0
                    best=up(rest,z)
                c.append(best)
            coeff[p].append((a,b,c))

@lru_cache(None)
def ceil_log(a):
    return (a**D-1).bit_length()
def up(a,b):
    return -((-a)//b)
logfloor=[0,0]
upper=[0,0]
v,coeff={},{}
@lru_cache(24000)
def power(p,j):
    return p**j

def basis(modulus,p,e):
    q=power(p,e)
    rem=modulus//q
    a=rem%q
    # A small inverse, then Newton lifting. Verify final congruence.
    j=min(e,128)
    x=pow(a,-1,power(p,j))
    while j<e:
        j=min(2*j,e)
        b=power(p,j)
        x=x*(2-a%b*x)%b
    assert a*x%q==1 and 0<x<q
    return x*rem

def half(d,C,Q):
    group=[0]
    for c in C:
        group=[(s+j)%Q for j in range(0,c*d,c) for s in group]
    return group

def test(d,L,H,M,mods,stat):
    Q=prod(power(p,e) for p,e in mods)
    assert Q>H and all(power(p,e)>d for p,e in mods)
    C=[basis(Q,p,e) for p,e in mods]
    mid=len(C)//2
    a=half(d,C[:mid],Q)
    b=sorted(half(d,C[mid:],Q))
    stat['leaves']+=1
    stat['halves']+=len(a)+len(b)
    # All half sums lie in [0,Q). Their unreduced sum has quotient 0 or 1.
    for x in a:
        for low,high in ((L-x,H-x),(Q+L-x,Q+H-x)):
            if high<0 or low>=Q: continue
            j=bisect_left(b,low)
            while j<len(b) and b[j]<=high:
                n=(x+b[j])%Q
                assert L<=n<=H
                for p,e in mods: assert n%power(p,e)<d
                stat['hits']+=1
                w=prod(range(n-d+1,n+1))
                # Trial division. No table of large primes is needed.
                for u in range(2,M+1):
                    while w%u==0: w//=u
                if w==1: raise ArithmeticError(('unexcluded',d,hex(n),M))
                stat['discarded']+=1
                j+=1

class Retry(Exception): pass

def block(d,L,H,stat):
    h=H.bit_length()
    F=((L-d+1).bit_length()-1)*d*D
    M=bisect_right(logfloor,d*h)-1
    assert 2<=M<limit
    P=primes[:(37 if d==2 else 17 if d==3 else 11)]
    f={p:valuation(d-1,p) for p in P}
    z=h*63//100
    while power(3,z)>H:z-=1
    while power(3,z+1)<=H:z+=1
    assert power(3,z)<=H<power(3,z+1)
    two=up(F,coeff[2][0][2][M])
    levels=24 if d==2 else 9
    levels=[i*M//levels for i in range(1,levels) if i*M//levels>=2]
    list_of_moduli=[]
    def branch(a,b,c,g):
        c=max(c,up(F-D*b,coeff[3][0][2][M]))
        a=max(a,two,c)
        if c>g or a>b:return
        sizes=[(power(p,e-f[p]),p,e-f[p]) for p,e in [(2,a),(3,c)] if e>f[p]]
        for p in P[2:]:
            best=0
            for A,B,ratios in coeff[p]:
                s=F-A*b-B*g
                if s<=0: continue
                # V_p(t) rises and ceil(s/C(t)) falls. We can stop early.
                best=max(best,up(s,ratios[M]))
                for t in reversed(levels):
                    if v[p][t]<=best: break
                    best=max(best,min(v[p][t],up(s,ratios[t])))
            if best>f[p]:sizes.append((power(p,best-f[p]),p,best-f[p]))
        Q=1
        target=H if h<960 else 128*H
        mods=[]
        for q,p,e in sorted(sizes,reverse=True):
            if q>H:return
            if q<=d:continue
            Q*=q
            mods.append((p,e))
            if h>=960:target*=d
            if Q>target:break
        count=len(mods)
        cost=d**(count//2)+d**((count+1)//2)
        need=Q<=target or cost>35000
        if need or (cost>11000 and max(2*(b-a),3*(g-c))>max(2,h//40)):
            if max(2*(b-a),3*(g-c))<=max(1,h//50):raise Retry
            if 2*(b-a)>=3*(g-c):
                j=(a+b)//2
                assert a<=j<b
                branch(a,j,c,g)
                branch(j+1,b,c,g)
            else:
                j=(c+g)//2
                assert c<=j<g
                branch(a,b,c,j)
                branch(a,b,j+1,g)
        else:
            list_of_moduli.append(mods)
    branch(1,h-1+f[2],0,z+f[3])
    for mods in list_of_moduli:test(d,L,H,M,mods,stat)
    stat['bands']+=1

def run():
    tables()
    total=Counter()
    for d in range(2,20):
        stat=Counter()
        start=97528
        while start<=end:
            h=start.bit_length()-1
            step=max(2,h//(100 if d==2 else 32 if d==3 else 13))
            while True:
                last=min(end,(1<<(h+step))-1)
                assert start<=last
                try:
                    block(d,start,last,stat)
                    break
                except Retry:
                    if step==1:raise ArithmeticError(('subdivision failure',d,h))
                    step=(step+1)//2
            start=last+1
        assert start==end+1 and stat['hits']==stat['discarded']
        print(d,dict(stat),flush=True)
        total.update(stat)
    print('PASS exact',dict(total),flush=True)

if __name__=='__main__':run()
