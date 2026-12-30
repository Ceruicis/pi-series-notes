"""Independent checks of the finite-sum formulas. Use Python 3 with mpmath.
All polynomial calculations and coefficient extraction use rational arithmetic.
The high-precision checks of partial sums do not enter the proof.
"""
from math import comb
from fractions import Fraction as Q
from mpmath import mp
mp.dps=105

def evalpoly(a,x):
    r=0
    for c in reversed(a):r=x*r+c
    return r
def der(a):return [i*c for i,c in enumerate(a)][1:]
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def plus(a,b):
    r=[0]*max(len(a),len(b))
    for i,v in enumerate(a):r[i]+=v
    for i,v in enumerate(b):r[i]+=v
    return r
def local(X,tau):
    assert evalpoly(X,tau)==1 and evalpoly(der(X),tau)==0
    g=der(der(X))
    return -tau**2*evalpoly(g,tau)/2,2+tau*evalpoly(der(g),tau)/evalpoly(g,tau)
def cheb(m):
    P=[1];Q1=[1,-2]
    for j in range(1,m):P,Q1=Q1,plus(mul([2,-4],Q1),[-x for x in P])
    assert Q1[0]==1 and all(v%2==0 for v in Q1[1:])
    return [0]+[-v//2 for v in Q1[1:]]
def binseq(m,N):
    for n in range(N+1):
        yield sum(((-256)**(n-k))*comb(n,k)*comb(m*k,n)*comb(2*k,k)**4
                  for k in range((n+m-1)//m,n+1))
def D(X,N):
    assert X[0]==0
    R=[1]+[0]*N;T=R.copy()
    for k in range(1,N+1):
        V=[0]*(N+1)
        for i in range(k-1,min(N,(len(X)-1)*(k-1)+1)):
            if not T[i]:continue
            for j in range(1,min(len(X),N+1-i)):V[i+j]+=X[j]*T[i]
        T=V;c=comb(2*k,k)**5
        for n in range(k,min(N,k*(len(X)-1))+1):
            R[n]+=(c*T[n])<<(10*(n-k))
    return R
def check(label,Z,t,mu,y,a=1,dig=55):
    value=mp.fsum(z*t**n*n*(n-1)*(a*n-mu) for n,z in enumerate(Z))
    diff=abs(value*mp.pi**2-y)
    print(label,'|pi^2 S - rhs|',mp.nstr(diff,6),flush=True)
    assert diff < mp.mpf(10)**(-dig)
def run():
    for m in range(2,26):
        X=[0]+[Q(m**m*(-1)**j*comb(m-1,j),(m-1)**(m-1)) for j in range(m)]
        assert local(X,Q(1,m))==(Q(m,2*(m-1)),Q(2,m-1))
        for k in range(12):
            for n in range(m*k+2):
                assert comb(n,k)*comb(m*k,n)==(0 if n<k else comb(m*k,k)*comb((m-1)*k,n-k))
    for m in (2,3,4,5,7,10):
        check('binomial m='+str(m),binseq(m,174),mp.mpf(1)/(256*m),
              mp.mpf(2)/(m-1),-mp.mpf(2)*m**2/(m-1)**2,1,31)
    for m in (2,3,4,5,7,10,19):
        X=cheb(m)
        z=mp.pi/(2*m);t=mp.sin(z)**2;v=mp.tan(z)
        assert abs(evalpoly(X,t)-1)<mp.mpf('1e-88')
        assert abs(evalpoly(der(X),t))<mp.mpf('1e-88')
        g=der(der(X))
        assert abs(-t**2*evalpoly(g,t)/2-(m*v/2)**2)<mp.mpf('1e-88')
        assert abs(2+t*evalpoly(der(g),t)/evalpoly(g,t)-(1+3*v**2)/2)<mp.mpf('1e-88')
        check('Chebyshev m='+str(m),D(X,260),t/1024,(1+3*v**2)/2,-(m*v)**3)
    for a,b in ((15,14),(4,3),(6,5),(11,10)):
        L=mul([1,-a],[1,b])
        X=plus([1],[-v for v in mul(L,L)])
        d=a+b
        assert local(X,Q(1,a))==(Q(d,a)**2,Q(2*a+8*b,d))
        assert local(X,-Q(1,b))==(Q(d,b)**2,Q(8*a+2*b,d))
        if a==15:
            assert evalpoly(L,Q(2,21))==-1
            assert Q(1,a)/Q(2,21)==Q(7,10) and -Q(1,b)/Q(2,21)==-Q(3,4)
            Z=D(X,684)
            check('two ratios +',Z,mp.mpf(1)/15360,142,-mp.mpf(8)*29**4/15**3,29)
            check('two ratios -',Z,-mp.mpf(1)/14336,148,-mp.mpf(8)*29**4/14**3,29)
    assert D(cheb(2),35)==[4**n*a for n,a in enumerate(binseq(2,35))]
    # Sign check for (6) using exact coefficients of the original examples.
    assert all(a<0 for a in list(binseq(3,150))[-10:])
    assert all(a<0 for m in (2,3,4,5) for a in D(cheb(m),150)[-10:])
    assert all(a<0 for a in D([0,2,419,-420,-44100],150)[-10:])
    print('All checks passed.')
if __name__=='__main__':run()
