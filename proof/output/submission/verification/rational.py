"""Extension to powers of windows. Uses the exact lookup and CRT routines.
Run python -B rational.py. No third-party package required.
"""
from exact import (Counter, bisect_right, isqrt, limit, end, D, v, coeff,
                   logfloor, primes, power, up, valuation, tables, test)
from math import factorial

def sieve(n):
    a=[1]*(n+1)
    for p in range(2,n+1):
        if a[p]==1:
            for j in range(p,n+1,p):
                a[j]=p
    return a

G=sieve(97527)
allp=[p for p in range(2,limit+1) if G[p]==p]
prev=[0,0]+[allp[bisect_right(allp,t)-1] for t in range(2,limit+1)]

def preliminary():
    assert all(factorial(u)<=32**valuation(u,2) for u in range(2,32))
    assert end.bit_length()==33220
    bounds=[]
    for w in range(17,33221):
        s=(10*w+4).bit_length()
        assert w-2>s
        bounds.append(w*s//(w-2-s))
    assert max(bounds)==19
    last=0
    passed=[]
    for n in range(2,len(G)):
        if G[n]==n: last=n
        P=G[n]
        prod=n
        for d in range(2,n-last+1):
            P=max(P,G[n-d+1])
            prod*=n-d+1
            if valuation(P,2)>(prod&-prod).bit_length()-1: continue
            if prod%factorial(P)==0: passed.append((n,d))
    assert passed==[(9,2),(10,3),(16,2),(25,2),(81,2),(225,2)]
    assert all(valuation(u,2)>=3*valuation(u,5) for u in range(2,11))
    assert all(valuation(u,2)>=valuation(u,3)+2*valuation(u,5) for u in range(2,7))
    print('maximum gap bound',max(bounds),'small windows',passed,flush=True)

class Retry(Exception): pass

def block(d,L,H,stat):
    h=H.bit_length()
    F=((L-d+1).bit_length()-1)*d*D
    cap_fact=bisect_right(logfloor,d*h)-1
    # Largest possible index is below the next prime beyond cap_fact.
    M=bisect_right(allp,cap_fact)
    M=allp[M]-1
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
                    if v[p][prev[t]]<=best: break
                    best=max(best,min(v[p][prev[t]],up(s,ratios[t])))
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
    preliminary()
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
    print('PASS rational',dict(total),flush=True)

if __name__=='__main__':run()
