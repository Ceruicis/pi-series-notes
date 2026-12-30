"""A second WZ family through the same order-25 kernel.  Polynomial
arithmetic below uses the rational field throughout."""
from fractions import Fraction as R
from math import gcd,prod
from collections import Counter
import json,sys
from flint import fmpq as Q,fmpq_poly as Z
z=Z([0,1]);o=Z([1]);h=Q(1,2)
def f(x,y):
    return (-144-1136*y-2176*x+1312*y**2-5184*x*y-9088*x**2-64*y**3
           +6016*x*y**2-5184*x**2*y-13824*x**3+128*y**4+6016*x**2*y**2-6912*x**4)
def g(x,y):
    return (3+46*y+268*y**2-76*x**2+616*y**3-536*x**2*y+480*y**4-832*x**2*y**2-32*x**4)
def rf(x,n):return prod((x+j for j in range(n)),start=o)
def edge(x,y,step):
    if step:
        U=rf(y-3*x-2-h,3)*rf(y-2*x-1-h,2)
        V=rf(y+3*x+h,3)*rf(y+2*x+h,2)
        return (y*(y-x)*(2*y-x)*f(x,y),U,-V*(y-x)*(2*y-x),U*(y+x+1)*(2*y+x+1))
    p=rf(2*y+h,2)*(y+h)*prod((y+i*x+h for i in (-3,-2,2,3)),start=o)
    d=4*(y+1)*(y+x+1)*(y-x+1)*rf(2*y+x+1,2)*rf(2*y-x+1,2)
    return g(x,y),(2*y-x+1)*(2*y+x+1),p,d
T=[(0,2),(0,1),(-3,1),(-2,1),(2,1),(3,1)]
L=[(0,1),(-1,1),(1,1),(-1,2),(1,2)]
def data(a,b):
    assert a>=0 and b>2*a and gcd(a,b)==1
    U=Counter();v=R((-1)**a,4**b)
    for i,j in T:
        m=i*a+j*b
        if m:
            v*=R(m)**m
            for k in range(abs(m)):U[R(2*k+1,2*abs(m))]+=1 if m>0 else -1
    for i,j in L:
        m=i*a+j*b;v/=m**m
        for k in range(1,m+1):U[R(k,m)]-=1
    assert U.pop(R(1))==-5
    return sorted((+U).elements()),sorted((-U).elements()),v
def simp(p,d):
    t=p.gcd(d)
    return p//t,d//t
def ratio(a,b,rev=False):
    x,y=a*z,b*z
    p,d,k,r=Z([]),o,o,o
    steps=[0]*b+[1]*a
    if rev:steps.reverse()
    for i in steps:
        u,v,U,V=edge(x,y,i)
        p,d=simp(p*v*r+u*k*d,d*v*r)
        k,r=simp(k*U,r*V)
        x+=i;y+=1-i
    return p,d,k,r
def q(x):return Q(x.numerator,x.denominator)
def generate(a,b,check=False):
    A,U,V=data(a,b)
    assert abs(V)<1
    p,d,k,r=ratio(a,b)
    if check:
        t,w,m,n=ratio(a,b,True)
        assert t*d==p*w and k*n==r*m
    assert k*(z+1)**5*prod((z+q(u)for u in U),start=o)==q(V)*r*prod((z+q(u)for u in A),start=o)
    W,t=divmod(p*prod((z/q(u)+1 for u in U),start=o),32*d)
    if t:
        e,l=simp(t,d)
        raise ArithmeticError(l)
    assert W.degree()==len(A)-3
    assert W[W.degree()]*prod(map(q,U),start=Q(1))==Q((b*b-a*a)*(4*b*b-a*a),a*a+b*b)*(1-q(V))
    pol=list(map(int,W.numer().coeffs()))
    m=gcd(*pol)
    return dict(a=a,b=b,A=list(map(str,A)),U=list(map(str,U)),q=str(V),P=[t//m for t in pol],C=str(R(int(W.denom()),m)))
def check_algebra():
    import sympy as S
    x,y,t,r,k=S.symbols("x y t r k")
    u=(t-1)/(t-r)
    X=-(t-1)**2/(r*(t-r))
    Y=(r-1)**2/(t*(t-r))
    Z=(t-r)**2/(4*r*(1-r)*t*(t-1))
    v=r/(r-1)
    assert S.cancel(1-X-Y-(r+t-1)**2/(r*t))==0
    assert S.cancel(1-Z-(2*r*t-r-t)**2/(4*r*t*(r-1)*(t-1)))==0
    assert S.cancel(X*Y*Z-(t-1)*(v-1)/(4*t**2*v**2))==0
    assert S.cancel(Y/X+v/((v-1)**3*t*(t-1)**2))==0
    H=S.S.Half
    U=prod(S.rf(y-a*x+H-a,a)for a in (2,3))
    V=prod(S.rf(y+a*x+H,a)for a in (2,3))
    m=S.rf(2*y+H,2)*(y+H)*(y+2*x+H)*(y+3*x+H)*(y-3*x-5*H)*(y-2*x-3*H)
    d=y*(y-x)*(2*y-x)*(y+x+1)*(2*y+x+1)*(2*y+x+2)*(2*y-x+1)
    expr=(m*f(x,y+1)-4*d*f(x,y)+4*V*(y-x)*(2*y-x+1)*g(x+1,y)
           +4*U*(y+x+1)*(2*y+x+2)*g(x,y))
    assert S.expand(expr)==0
    # Independently check shift ratios and Guillera's boundary sum.
    n=x;B=120*n**2+84*n*k+34*n+10*k+3
    Z=-(k+H)**3*B.subs(k,k+1)-(2*n-k-H)*(n+k+1)**2*B
    assert S.expand(Z-4*(n+H)**3*(2*n-k+H)*(2*n-k-H)+256*n**3*(n+k+1)**2)==0
    assert S.expand(g(0,y)-(2*y+1)**2*B.subs({n:y,k:0}))==0
    print('Two squares and both polynomial WZ identities verified.')
def pole_table():
    from itertools import product
    J=set()
    for (a,b),(i,j) in product(T,L):
        d=abs(a*j-b*i)
        for u,v in product([R(k,2*d)for k in range(2*d)],repeat=2):
            if (a*u+b*v)%1==R(1,2) and not (i*u+j*v)%1:J.add((u,v))
    assert len(J)==49
    for u,v in sorted(J):
        t=[q for q in T if (q[0]*u+q[1]*v)%1==R(1,2)]
        l=[q for q in L if not (q[0]*u+q[1]*v)%1]
        def vert(k):
            x=k-u
            return min(sum(i*x+j*(n-v+1)<=0 for i,j in l)
                        -sum(i*x+j*(n-v)<0 for i,j in t)for n in range(-8,9))
        for neg in [False,True]:
            r=int(neg and (-3,1) in t)
            bound=min(len(l)-len(t)+r,-r)
            if neg and not u and v==R(1,2):
                assert bound==-2
                continue
            assert len(l)-len(t)>=bound
            assert max(vert(k)for k in (0,1,2))>=bound
    print('All 49 pairs verified for both signs of b-3a.')
def check():
    from pathlib import Path
    import re
    check_algebra();pole_table()
    count=0
    for b in range(1,17):
        for a in range((b-1)//2+1):
            if gcd(a,b)!=1 or abs(data(a,b)[-1])>=1:continue
            generate(a,b,True);count+=1
    H=generate(1,4,True)
    assert (H['q'],H['C'],len(H['A']),len(H['P']))==('-16777216/44840334375','189995609279692800',25,23)
    import mn_wz
    W=mn_wz.generate(1,5)
    assert all(W[t]==H[t]for t in ('A','U')) and R(W['q'])==256*R(H['q'])
    article=Path(__file__).with_name('mn2_wz_zh.md')
    if article.exists():
        blocks=re.findall(r'~~~text\n([^~]+)~~~',article.read_text(encoding='utf8'))
        assert len(blocks)==1 and list(map(int,blocks[0].split()))==H['P']
        print('All 23 printed coefficients verified.')
    print(count,'directions verified, including the second order-25 identity.')
if __name__=='__main__' and sys.argv[1:]==['--check']:check()
elif __name__=='__main__':
    for a,b in ([tuple(map(int,sys.argv[1:]))]if len(sys.argv)>1 else [(0,1),(1,3),(1,4)]):
        print(json.dumps(generate(a,b,True)))
