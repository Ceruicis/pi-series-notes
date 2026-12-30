"""One WZ form, including a rational argument for the order-25 kernel of M,N.
All coefficient arithmetic is exact.  The generated P has primitive integer
coefficients.  The right hand side is C/pi^2.
"""
from fractions import Fraction as R
from math import prod,gcd
from collections import Counter
from flint import fmpq_poly as Z,fmpq as Q
import json,sys
h=Q(1,2);o=Z([1]);z=Z([0,1])
def f(x):return Q(x.numerator,x.denominator)
def P(x,y):
 return (60544*x**6 + (123584*y+133728)*x**5 +(98240*y**2+229184*y+114320)*x**4 +(39488*y**3+146944*y**2+157728*y+47824)*x**3 +(8768*y**4+44928*y**3+75936*y**2+49600*y+10208)*x**2 +(1088*y**5+6848*y**4+15536*y**3+15680*y**2+6988*y+1062)*x+(2*y+1)**3*(2*y+3)**2*(2*y+5))
def rf(x,n):return prod((x+j for j in range(n)),start=o)
def edge(x,y,dx):
    A=x+y;B=2*x+y;C=3*x+y;D=y-x;E=3*x;L=4*x+y
    if dx:
        return (y*P(x,y),32*(D-h)*(B+1)*rf(L+1,3),
                -(A+h)*rf(B+h,2)*rf(C+h,3)*rf(E+h,3),
                (D-h)*(x+1)*(A+1)*rf(B+1,2)*rf(L+1,4))
    return (x*(6*x+4*y+1),o,(A+h)*(B+h)*(C+h)*(D+h),(y+1)*(A+1)*(B+1)*(L+1))
def data(a,b):
    assert 0<a<b and gcd(a,b)==1
    pos=(a+b,2*a+b,3*a+b,b-a,3*a);neg=(a,b,a+b,2*a+b,4*a+b)
    C=Counter(R(2*k+1,2*m)for m in pos for k in range(m))
    C.subtract(R(k,m)for m in neg for k in range(1,m+1))
    assert C.pop(R(1))==-5
    A=sorted((+C).elements());U=sorted((-C).elements())
    q=R((-1)**a*prod(t**t for t in pos),prod(t**t for t in neg))
    assert abs(q)<1 and len(A)==len(U)+5
    return A,U,q
def simplify(p,d):
    c=p.gcd(d)
    return p//c,d//c
def ratio(a,b,reverse=False):
    x,y=a*z,b*z
    p,d,k,r=Z([]),o,o,o
    steps=[0]*b+[1]*a
    if reverse:steps.reverse()
    for i in steps:
        A,B,C,D=edge(x,y,i)
        p,d=simplify(p*B*r+k*A*d,d*B*r)
        k,r=simplify(k*C,r*D)
        x+=i;y+=1-i
    return p,d,k,r
def generate(a,b,check=False):
    A,U,q=data(a,b)
    p,d,k,r=ratio(a,b)
    if check:
        t,l,v,w=ratio(a,b,True)
        assert t*d==p*l and k*w==r*v
    assert k*(z+1)**5*prod((z+f(v)for v in U),start=o)==f(q)*r*prod((z+f(v)for v in A),start=o)
    W,t=divmod(p*prod((z/f(v)+1 for v in U),start=o),2*d)
    assert not t and W.degree()==len(A)-3
    assert W[W.degree()]*prod(map(f,U),start=Q(1))==b*(4*a+b)*(1-f(q))
    pol=list(map(int,W.numer().coeffs()))
    g=gcd(*pol)
    return dict(a=a,b=b,A=list(map(str,A)),U=list(map(str,U)),q=str(q),P=[t//g for t in pol],C=str(R(int(W.denom()),g)))
def check_form():
    import sympy as S
    x,y,u=S.symbols('x y u')
    A=x+y;B=2*x+y;C=3*x+y;D=y-x;E=3*x;L=4*x+y
    m=S.S.Half
    U=(A+m)*(B+m)*(C+m)
    V=(A+1)*(B+2)*(L+4)
    H=6*x+4*y+1
    T=U*((D-m)*P(x,y+1)+32*(B+1+m)*S.rf(C+1+m,2)*S.rf(E+m,3)*(H+6))
    J=V*(y*P(x,y)-32*x*(B+1)*S.rf(L+1,3)*(D-m)*H)
    assert S.expand(T-J)==0
    assert S.cancel(2/u+9/(3*u+1)+1/(1-u)-16/(4*u+1)
              -2*(6*u**2+3*u+1)/(u*(1-u)*(3*u+1)*(4*u+1)))==0
    # Verify the geometric specialization and its two-variable lift.
    t,v=S.symbols('t v')
    X=-(1-v)**3*t/(4*v*(1-t)*(1-v*t)**2)
    Y=(1-t)/(1-v*t);Z0=4*v*t*(1-v*t)
    assert S.cancel(1-Z0-(1-2*v*t)**2)==0
    assert S.cancel(t*(1-t)*v*(1-v)*(1-X-Y)-(t*(1-v)*(1+v-2*v*t)/(2*(1-v*t)))**2)==0
    assert S.cancel(X*Z0**2+4*t**3*v*(1-v)**3/(1-t))==0
    assert S.cancel(Y*Z0-4*t*(1-t)*v)==0
    print('WZ equation, square identities and convexity verified.')
def pole_table():
    from itertools import product
    U=[(1,1),(2,1),(3,1),(-1,1),(3,0)]
    V=[(1,0),(0,1),(1,1),(2,1),(4,1)]
    levels=set()
    for (a,b),(i,j) in product(U,V):
        d=abs(a*j-b*i)
        for u,v in product([R(k,2*d)for k in range(2*d)],repeat=2):
            if (a*u+b*v)%1==R(1,2) and not (i*u+j*v)%1:levels.add((u,v))
    assert len(levels)==19
    for u,v in levels:
        us=[(i,j)for i,j in U if (i*u+j*v)%1==R(1,2)]
        vs=[(i,j)for i,j in V if not (i*u+j*v)%1]
        x=-u if not u or (us==[(-1,1)] and vs==[(4,1)]) else 1-u
        assert x>=0 or (3,0) not in us
        def val(y):
            return (sum(i*x+j*y+j<=0 for i,j in vs)
                   -sum(i*x+j*y<0 for i,j in us))
        # All changes in the order occur at -4 <= y <= 4.
        assert min(val(n-v) for n in range(-6,7))>=min(0,len(vs)-len(us))
    print('All 19 fractional pairs verified.')
def check():
    check_form();pole_table()
    count=0
    for b in range(2,15):
        for a in range(1,b):
            if gcd(a,b)!=1:continue
            if 27**a*a**(2*a)*(3*a+b)**(3*a+b)*(b-a)**(b-a)>=b**b*(4*a+b)**(4*a+b):continue
            generate(a,b,True);count+=1
    H=generate(1,5,True)
    assert (H['q'],H['C'],len(H['A']),len(H['P']))==('-4294967296/44840334375','62342309294899200',25,23)
    from pathlib import Path
    import re
    article=Path(__file__).with_name('mn_wz_zh.md')
    if article.exists():
        blocks=re.findall(r'~~~text\n([^~]+)~~~',article.read_text(encoding='utf8'))
        assert len(blocks)==1 and list(map(int,blocks[0].split()))==H['P']
        print('All 23 printed coefficients verified.')
    print(count,'directions verified, including the order-25 identity.')
if __name__=='__main__':
    if sys.argv[1:]==['--check']:check()
    else:
        for a,b in ([tuple(map(int,sys.argv[1:]))]if len(sys.argv)>1 else [(1,2),(1,3),(1,5)]):
            print(json.dumps(generate(a,b)))
