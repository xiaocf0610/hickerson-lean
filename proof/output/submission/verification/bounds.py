"""Verify the paper's new prime-weight and length bounds with integers and fractions."""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

C = [736,-1000,-668,52,-164,334,-328]
E = [0,736,472,400,328,270,230,199,173,154,138]
D = 256000

def exp_bounds(t):
    y = Q(t,1000)
    term = s = Q(1)
    for i in range(1,61):
        term *= y/i
        s += term
    return s, s+term*y/(61-y)

def tail():
    for k in range(200):
        assert sum(c*(k//i) for i,c in enumerate(C,1)) >= E[min(10,k)]
    slope = sum(Q(c,i) for i,c in enumerate(C,1))
    assert slope == Q(82,35) and 200*slope-52*Q(3,4)-334*Q(5,6)>138
    assert sum(map(abs,C))==3282 and sum(max(c,0) for c in C)==1122
    logs = [0,694,1100,1386,1610,1790,1947]
    for i in range(2,8):
        lo,hi = exp_bounds(logs[i-1])
        assert (lo>i if C[i-1]<0 else hi<i)
    B = sum(-Q(c*logs[i-1],1000*i) for i,c in enumerate(C,1))
    assert B == Q(541022,875)
    assert exp_bounds(10550)[1]<40000<exp_bounds(10600)[0]
    assert (Q(676,10)-slope)*Q(955,100) > B+Q(3282,3000)+Q(1122,40000)
    assert exp_bounds(Q(69314,100))[1]<2 and Q(69314,100000)*1443>1000
    print("Tail constants",slope,B)

def blocks():
    sieve = bytearray([1])*40000
    for p in range(2,201):
        if sieve[p]:
            for m in range(p*p,40000,p):
                sieve[m]=0
    bits=[0]
    z=1
    for m in range(1,40000):
        if sieve[m]: z*=m
        bits.append(z.bit_length()-1)
    for a,cap in [(2,8000),(8001,39999)]:
        ends,slacks=[],[]
        while a<=cap:
            correction=sum((E[j-1]-E[j])*bits[a//j] for j in range(2,11))
            low=a*max(0,1000*((a**256).bit_length()-1)-1443*256)
            def gaps(b):
                u=736*(bits[b]+1)-correction
                if cap==8000:
                    return (4340000000-694*u,69*max(66437*D,low)-D*(u+9000))
                return (338*low-5*D*u,)
            b=a
            assert min(gaps(b))>0
            while b<cap and min(gaps(b+1))>0: b+=1
            ends.append(b)
            slacks.append(gaps(b))
            a=b+1
        assert len(ends)==27 and ends[-1]==cap
        print("Endpoints",ends)
        print("Minimum slacks",tuple(map(min,zip(*slacks))))

def lengths():
    assert 2**33219<10**10000<=2**33220 and 2**66437<10**20000
    for u in range(263):
        v=u-u.bit_count()
        k=5 if u<61 else 6 if u<131 else 7
        assert factorial(u)<=2**(k*v)
        if u<64: assert factorial(u)<=max(32,u)**v
    for k in range(8,15): assert 70*(k*(k+2)+k+1)+104<=26*2**k
    primes = [61,131,263,523,1063,2129,4259,8513,17033,34061]
    for p in primes: assert all(p%i for i in range(2,isqrt(p)+1))
    limits = [115,227,487,1027,2093,4223,8477,16997,33220]
    for w in range(17,33221):
        s=(10*w+4).bit_length()
        assert 20*(w-2)>=s*(w+20) and 19+2*w+2<2**17
        if w<=115:
            k=5 if w<=25 else 6 if w<=95 else 7
            assert w+35<primes[k-5] and k*(w-1)<=9*(w-2-k)
            k=5 if w<=48 else 6
            assert w+12<primes[k-5] and k*(w+4)<=7*(w-2)
        else:
            k=next(i+6 for i,end in enumerate(limits) if w<=end)
            p=primes[k-5]
            assert w+35<p and (k==7 or 25*p<=52*2**k)
            assert k*(w-1)<=(k+1)*(w-2-k)
    print("Length ceilings",list(zip(limits,range(6,15))))

if __name__=="__main__":
    tail()
    blocks()
    lengths()
    print("PASS seven-term majorant, 54 blocks and length ceilings")
