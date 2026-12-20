"""Length bounds and all small windows. Standard library only."""
from math import factorial,prod
from functools import lru_cache

def check(t):
    if not t:raise ArithmeticError

def v(u,p):
    s=0
    while u%p==0:u//=p;s+=1
    return s

@lru_cache(None)
def reps(n,u):
    if n==1:return 1
    if u<2:return 0
    q,r=divmod(n,factorial(u))
    return reps(n,u-1)+(reps(q,u) if r==0 else 0)

def main():
    check(all(factorial(u)<=32**v(factorial(u),2) for u in range(2,32)))
    check((10**10000).bit_length()==33220)
    ds=[]
    for w in range(17,33221):
        s=(10*w+4).bit_length()
        check(w-2>s)
        ds.append(w*s//(w-2-s))
    check(max(ds)==19)
    print('Length bound in the finite range:',max(ds))
    N=97527
    G=[1]*(N+1)
    for p in range(2,N+1):
        if G[p]==1:
            for i in range(p,N+1,p):G[i]=p
    survivors=[]
    count=0
    gap=0
    for n in range(2,N+1):
        if G[n]==n:last=n
        gap=max(gap,n-last)
        W,P=n,G[n]
        for d in range(2,n-last+1):
            W*=n-d+1
            count+=1
            P=max(P,G[n-d+1])
            # Divide by the factors of P! separately, stopping at first failure.
            z=W
            for j in range(2,P+1):
                z,rem=divmod(z,j)
                if rem:break
            else:survivors.append((n,d,W,P))
    check(count==670802 and gap==71)
    check(survivors==[(9,2,72,3),(10,3,720,5),(16,2,240,5),
                      (25,2,600,5),(81,2,6480,5),(225,2,50400,7)])
    print('Windows, maximum gap:',count,gap)
    for idx,(n,d,W,P) in enumerate(survivors):
        b=next(j for j in range(P+1,2*P+1) if G[j]==j)-1
        check(b<=n-d)
        print(n,d,W,P,b,tuple(v(W,p) for p in (2,3,5)))
        if idx>2:
            def linear(z):
                return v(z,2)-(v(z,3)+2*v(z,5) if b==6 else 3*v(z,5))
            check(linear(W)<0 and all(linear(factorial(j))>=0 for j in range(2,b+1)))
        for e in range(1,33):
            check(reps(W**e,b)==(e//2+1,e+1,1,0,0,0)[idx])
        reps.cache_clear()
    print('PASS six windows, separating forms, sample multiplicities through e=32')
if __name__=='__main__':main()
