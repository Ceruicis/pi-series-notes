"""An exact two-direction WZ generator for the slopes 1 <= b/a < 7+4 sqrt(3).
Run python -B linear_pair.py [a b] to obtain (A,U,q,P,C) with RHS C*sqrt(2)/pi^2.
Requires python-flint.  --check verifies the algebra independently with SymPy.
Polynomial coefficients are in ascending order.
"""
from collections import Counter
from fractions import Fraction as Q
from math import prod,gcd
from flint import fmpq as q, fmpq_poly as poly
import sys,json
z=poly([0,1]);o=poly([1]);h=q(1,2)
def pack(p,d):
    f=p.gcd(d)
    return p//f,d//f
def edge(x,y):
    # F_x/K and K(x+1,y)/K(x,y); swap x,y for a y edge
    m=x+y;u=3*x-y;v=3*y-x
    return ((y**2*(10*x+2*y+1),v-h),
            (-(m+h)*(u+h)*(u+h+1)*(u+h+2),32*(m+1)*(x+1)**2*(v-h)))
def ratio(a,b,order=0):
    p,d=o,o
    P,T=poly([]),o
    x,y=a*z,b*z
    for step in ([0]*a+[1]*b if order==0 else [1]*b+[0]*a):
        (w,v),(u,t)=edge(x,y) if step==0 else edge(y,x)
        P,T=pack(P*d*v+w*p*T,T*d*v)
        p,d=pack(p*u,d*t)
        if step==0:x+=1
        else:y+=1
    return P,T,p,d
def data(a,b):
    m=a+b;u=3*a-b;v=3*b-a
    assert 1<=a<=b and gcd(a,b)==1 and 14*a*b>a*a+b*b
    counts=Counter()
    for j in (m,u,v):
        if j:
            for k in range(abs(j)):counts[Q(2*k+1,2*abs(j))]+=1 if j>0 else -1
    for j in (m,a,a,b,b):
        for k in range(1,j+1):counts[Q(k,j)]-=1
    assert counts.pop(1)==-5
    A=sorted((+counts).elements());U=sorted((-counts).elements())
    V=Q((-1)**(m+max(-u,0)),32**m*a**(2*a)*b**(2*b))*Q(abs(u))**u*v**v
    assert len(A)==5+len(U) and abs(V)<1
    return A,U,V
def f(t):
    return q(t.numerator,t.denominator)
def generate(a,b,check=False):
    A,U,V=data(a,b)
    p,t,r,s=ratio(a,b)
    if check:
        p1,t1,r1,s1=ratio(a,b,1)
        assert p*t1==p1*t and r*s1==r1*s
    assert r*(z+1)**5*prod((z+f(u) for u in U),start=o)==s*f(V)*prod((z+f(v) for v in A),start=o)
    P,L=divmod(p*prod((1+z/f(u) for u in U),start=o),t)
    assert L.is_zero() and P.degree()==len(A)-3
    assert P[P.degree()]*prod(map(f,U),start=q(1))==q(64*a*a*b*b,14*a*b-a*a-b*b)*(1-f(V))
    # Scale so P is primitive integral.
    den=int(P.denom())
    T=[int(v) for v in P.numer().coeffs()]
    d=gcd(*T)
    res=dict(a=a,b=b,A=list(map(str,A)),U=list(map(str,U)),q=str(V),
             P=[t//d for t in T],C=str(Q(den,2*d)))
    return res
def algebra():
    import sympy as S
    x,y,s=S.symbols('x y s')
    def e(x,y):
        m=x+y;u=3*x-y;v=3*y-x
        h=S.S.Half
        return (y**2*(10*x+2*y+1)/(v-h),
                -(m+h)*S.rf(u+h,3)/(32*(m+1)*(x+1)**2*(v-h)))
    l,rx=e(x,y);v,ry=e(y,x)
    D=(72*x**3+600*x**2*y+156*x**2+600*x*y**2+632*x*y+
       78*x+72*y**3+156*y**2+78*y+9)/(128*(1+x+y))
    assert S.cancel(l+rx*e(y,x+1)[0]-D)==0
    assert S.cancel(v+ry*e(x,y+1)[0]-D)==0
    g=9/(1-3*s)+2/s-1/(3-s);H=s*s-14*s+1
    assert S.expand((1-3*s)**3-32*(3-s)*s*s-(5*s+1)*H)==0
    assert S.expand((3-s)**3-32*(1-3*s)+(5+s)*H)==0
    assert S.rem(S.cancel((1+5*s)**2-s*s*(3-s)**2*(1+s)*g).as_numer_denom()[0],H,s)==0
    print('Both WZ edges, the diagonal expression and the saddle verified.')
def check():
    algebra()
    f=generate(1,1,True)
    assert (f['q'],f['P'],f['C'])==('1/64',[9,156,944,1344],'64')
    f=generate(1,3,True)
    assert (f['q'],f['P'],f['C'])==('16/729',
        [14189175,665489160,12339711936,113706598912,593891434496,1876206485504,
         3655307624448,4292224221184,2783809896448,765577920512],'100663296')
    N=0
    for a in range(1,5):
        for b in range(a,min(14*a,25)):
            if gcd(a,b)==1 and 14*a*b>a*a+b*b:
                generate(a,b,True);N+=1
    print(N,'coprime slopes checked, including (1,1), (1,2), (1,3), (1,13).')
if __name__=='__main__':
    if sys.argv[1:]==['--check']:check()
    else:
        for a,b in ([tuple(map(int,sys.argv[1:]))] if len(sys.argv)>1 else [(1,1),(1,2),(1,3),(1,4)]):
            print(json.dumps(generate(a,b),ensure_ascii=False))
