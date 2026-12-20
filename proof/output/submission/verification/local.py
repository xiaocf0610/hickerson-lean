"""Verify the local computation and the log comparisons in the paper."""
from fractions import Fraction as Q
from math import isqrt, factorial

def check(t):
    if not t:raise ArithmeticError

def exp_bounds(y):
    term=total=Q(1)
    for i in range(1,61):
        term*=y/i
        total+=term
    check(0<y<61)
    return total,total+term*y/(61-y)

def logs(x,L,U):
    check(exp_bounds(L)[1]<x<exp_bounds(U)[0])

def main():
    N=10**6
    X=(1739099,1321429)
    E=[0,736,472,400,328,270,230,199,173,154,138]
    a=Q(23567,100000)
    q=Q(13,4)
    check(a-Q(1,6)-Q(69,1000)==Q(1,300000))
    for z,f in zip(X,[Q(3,4),Q(1,12)]):
        check(1<Q(z,N)**8<q**4*f)
    mean=Q(2*(sum(X)-2*N),9*N)
    check(mean-a==Q(13,4500000))
    print('Slope excess over 0.23567:',mean-a)
    check(-Q(1,2)>=a-Q(E[1],1000) and 0>=2*a-Q(E[2],1000))
    print('m, b_m, J_0, J_1, excess scaled by 18 N^2')
    for m in range(3,11):
        b=isqrt((m*m-4)*N*N)
        gains=[]
        for z,k in zip(X,[3,7]):
            if m<=k:
                check((N*N+z*z)*(m-2)<=2*m*N*N)
                gains.append(2*(z*z-N*N)*(m-2))
            else:
                gains.append(4*(z*b-m*N*N))
        R=sum(gains)-18*N*N*(a*m-Q(E[m],1000))
        check(R>0)
        print(m,b,*gains,R)
    check(max(Q(3,2)+m*a-Q(E[m],1000) for m in range(1,5))==Q(211468,100000))
    check(max(5*a,Q(211468,100000))<Q(11,5))
    logs(2,Q(69314,10**5),Q(69315,10**5))
    logs(3,Q(1098,1000),Q(11,10))
    logs(q,Q(1178,1000),Q(59,50))
    logs(q-1,Q(4,5),Q(811,1000))
    logs(10,Q(230258,10**5),Q(230259,10**5))
    check(exp_bounds(Q(12))[0]>5*23025)
    B=Q(11,10)+2*Q(59,50)*(1+q/(q-1))-2*Q(4,5)-Q(483,100)
    check(B==Q(79,180))
    cost=(Q(5,3)+Q(3,2))*Q(7,10)+(Q(1,2)+Q(11,5)+Q(1,6))*Q(11,10)+B
    check(cost<6 and Q(69,1000)*54<6)
    print('Upper bound on constant in pair inequality:',cost)
    # Starting estimates for the height comparison
    for slope,base in ((Q(69,1000),Q(4340,3)),(Q(14,10000),0)):
        check(slope*23024>base+Q(1472,1000)*12+Q(7,2))
        check(slope*23025>Q(1472,1000))
    print('PASS local table, exceptional losses, global budget and logs')
if __name__=='__main__':main()
