"""Exact verification of the WZ identity for T0. Only SymPy is needed.
Run without -O. No atlas data or numerical summation are used.
"""
import sympy as s
from math import prod
x,y=s.symbols('x y')
half=s.Rational(1,2)
p0=[14189175,665489160,12339711936,113706598912,593891434496,1876206485504,
    3655307624448,4292224221184,2783809896448,765577920512]

def rf(t,n):
    return prod(t+j for j in range(n))

def Q(x,y):
    return 2**28*(4*x-1)*(8*x-1)*(2*x+2*y+1)

def row(x,y):
    a=8*x+4*y+half
    A=rf(a,8)*rf(4*x+half,4)/2**20
    D=rf(4*x,4)*rf(3*x+y+1,3)**2*(x-y)**2
    L=rf(a,4)*(x-y)**2
    R=rf(4*y+half,4)*(3*x+y+3)**2
    return L,R,D*Q(x,y)-A*Q(x+1,y)

def certificate():
    def pol(f):
        return s.Poly(f,x,domain=s.QQ)
    h=[pol(sum(t*x**j for j,t in enumerate(p0)))]
    for k in range(12):
        L,R,T=map(pol,row(x,k))
        U,rem=divmod(R*h[-1]+T,L)
        assert rem.is_zero and U.degree()==9
        h.append(U)
    # The first seven values prescribe P. The other six are checks.
    P=s.expand(sum(t.as_expr()*prod((y-j)/(k-j) for j in range(7) if j!=k)
                    for k,t in enumerate(h[:7])))
    for k in range(13):
        assert pol(P.subs(y,k))==h[k]
    p=s.Poly(P,x,y,domain=s.ZZ)
    assert p.degree_list()==(9,6) and p.total_degree()==9
    L,R,T=row(x,y)
    assert s.Poly(L*P.subs(y,y+1)-R*P-T,x,y).is_zero
    return P

def saddle():
    a=s.sqrt(3)-1
    assert s.simplify((2+a)**2*(1-a)-a**2*(3+a))==0
    assert s.simplify((2+a)**8/(16*(3+a)**6*(1-a)**2))==1
    assert s.simplify(4/a-4/(2+a)+2/(1-a)+2/(3+a))==12
    assert s.simplify((1-a*a)/(a**4*(3+a))-s.sqrt(3)/4)==0
    assert 24*2**22==100663296
    print("Saddle, curvature and normalization verified.")

def ratio():
    u=[s.Rational(j,16) for j in range(1,16) if j%4]
    v=[s.Rational(j,4) for j in range(1,4)]+[s.Rational(j,3) for j in (1,2)]*2
    a=rf(8*x+half,8)*rf(4*x+half,4)
    b=2**20*rf(4*x+4,4)*rf(3*x+3,3)**2*(x+1)**2
    assert s.Poly(729*a*(x+1)**5*prod(x+1+i for i in v)-
                  16*b*prod(x+i for i in u),x).is_zero
    print("Pochhammer conversion verified.")

if __name__=='__main__':
    ratio()
    P=certificate()
    print("Bivariate polynomial identity verified. P has",len(s.Poly(P,x,y).terms()),"terms.")
    saddle()
