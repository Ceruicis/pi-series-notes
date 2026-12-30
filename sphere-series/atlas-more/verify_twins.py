"""Exact reductions for C/D/Q and the Euler integrals with a common 3F2.
This checks identities of summands and integral coefficients, not the conjectural values."""
import json,sys
from pathlib import Path
from math import prod
import sympy as s
from sympy import Rational as R
x=s.Symbol("n");u,v=s.symbols("u v")
H=R(1,2)
folder=Path(__file__).resolve().parent
rows=json.loads((folder/"twin_inputs.json").read_text(encoding="utf8"))
def parse(i):
    r=rows[i];d=s.sqrt(r["radicand"])
    A=list(map(R,r["A"].split(",")));U=list(map(R,r["U"].split(",")))
    C=list(map(int,r["P"].split(",")));D=list(map(int,r.get("P1","").split(","))) if r.get("P1") else [0]*len(C)
    p=sum((a+b*d)*x**j for j,(a,b) in enumerate(zip(C,D)))
    assert len(C)==len(D)==len(A)-2 and len(A)==len(U)+5
    g,h=map(R,r['q'])
    return A,U,g+h*d,p
def ff(j,b=1):
    # Ratio (b)_{j(n+1)}/(b)_{jn}
    return prod(j*x+b+r for r in range(j))
def check(i,z):
    A,U,q,p=parse(i)
    assert s.cancel(z*(1+x)**5*prod(x+r for r in U)-q*prod(x+r for r in A))==0,i
cases=[
    (('C','C14'),26,(1,1,2,2,3,3),(1,3,5,13),2**28*5**13),
    (('D','D20'),28,(1,1,2,3,4,5),(1,2,7,8),2**24*3**28),
    (('Q','Q24'),26,(1,1,4,5,7,8),(1,4,2,3),5**26)]
def twins():
    for names,d,w,(a,b,c,e),J in cases:
        assert parse(names[0])[2]==parse(names[1])[2]
        for nm,z in zip(names,(1,H)):
            check(nm,ff(d)*ff(a,z)*ff(b,z)/(J*prod(map(ff,w))*ff(c,z)*ff(e,z)))
    for nm,z in zip(('N08','N09'),(1,H)):
        check(nm,ff(7,z)/(13**7*ff(1,z)*ff(2)*ff(1)**4))
def legs(i):
    if i.startswith('B'):
        d=s.sqrt(5) if i=='B+' else -s.sqrt(5)
        c=s.expand(((d-1)/2)**10)/5**15
        return [((2,3,0),(4,1,H),4**4*c),((2,1,H),(4,6,0),4**2*c),
                ((2,8,0),(3,1,H),4**3*c)]
    return {'C':[((5,1,H),(12,1,H),R(64,5**13))],
        'C14':[((2,3,0),(3,10,0),R(1,5**13))],
        'D20':[((2,5,0),(6,8,H),R(4**6,3**28))]}[i]
def leg_ratio(V):
    a,b,e=V
    return ff(a+b,1-e)/(ff(a)*ff(b,1-e))
def factor(V,k):
    a,b,e=V
    if k>0: return prod((b*x-e-i)/(a*x+i+1) for i in range(k))
    return prod((a*x-i)/(b*x+1-e+i) for i in range(-k))
def poles(V):
    a,b,e=V
    D={}
    for j in range(1,a): D[R(j,a)]=j
    for j in range(1,b+int(bool(e))): D.setdefault((R(j)-e)/b,-j)
    return D
def simple(V,r):
    k=poles(V)[r];m=abs(k);sg=1 if k>0 else -1
    a,b,e=V
    z=prod((a*x+1+i if k>0 else b*x+1-e+i)for i in range(m))
    # solve a triangular Newton interpolation problem on the pole set
    P=s.Poly(s.cancel(z/(x+r)),x,domain='QQ')
    D=[0]*(m+1)
    for i in range(m,0,-1):
        c=-(R(i,a) if k>0 else (R(i)-e)/b)
        Z=s.Poly(s.cancel(z*factor(V,sg*i)),x,domain='QQ')
        D[i]=P.eval(c)/Z.eval(c)
        P-=Z.mul_ground(D[i])
    D[0]=P.eval(0)/z.subs(x,0)
    assert not s.expand(P.as_expr()-D[0]*z)
    return {i*sg:v for i,v in enumerate(D)if v}
def reduce(i,V,W):
    A,U,q,p=parse(i)
    assert set(U)<=poles(V).keys()|poles(W).keys()
    assert all(U.count(r)==1 or U.count(r)==2 and r in poles(V)and r in poles(W) for r in U)
    D=prod((x+r)/r for r in U)
    Q=s.div(p,D,x)[0]
    out={(0,0):Q.subs(x,0)}
    for r in sorted(set(U)):
        m=U.count(r)
        L=s.cancel(D/(x+r)**m)
        h=L.subs(x,-r);w=p.subs(x,-r)
        coeff=[w/h] if m==1 else [(s.diff(p,x).subs(x,-r)*h-w*s.diff(L,x).subs(x,-r))/h**2,w/h]
        for j,z in enumerate(coeff,1):
            F=simple(V,r) if r in poles(V) else None
            G=simple(W,r) if r in poles(W) else None
            if j==1:
                if F is None or G is not None and len(G)<len(F):F={0:1}
                else:G={0:1}
            for k,h0 in F.items():
                for l,h1 in G.items():out[k,l]=out.get((k,l),0)+z*h0*h1
    a,b=Q.coeff(x,2),Q.coeff(x,1)
    assert a!=0
    val=sum(s.expand(c)*factor(V,k)*factor(W,l) for (k,l),c in out.items())
    assert s.cancel(val+a*x*x+b*x-p/D)==0
    return a,b,dict(sorted((t,s.expand(c))for t,c in out.items()if s.expand(c)))
def check_integrals(display=False):
    for i in ("B+","B-","C","C14","D20"):
        for V,W,K in legs(i):
            check(i,K*ff(6)/(ff(3)*ff(1)**3)*leg_ratio(V)*leg_ratio(W))
            a,b,D=reduce(i,V,W)
            if i[0]=='B' and V==(2,3,0):
                r=s.sqrt(5) if i=='B+' else -s.sqrt(5)
                assert 10*a==20071875000+4125000000*r
                assert 10*b==736406250+1099218750*r
                assert {j:10*c for j,c in D.items()}=={
                    (-2,0):150258240-67320000*r,(-1,0):348236640-157896000*r,
                    (0,0):129490601-7529525*r,(1,0):184083200-81440000*r,
                    (0,1):218370898-95749450*r,(0,2):208631808-93139200*r,
                    (0,3):69543936-31046400*r}
            print(i,V,W,len(D))
            if display:print(a,b,D)
if __name__=="__main__":
    twins()
    check_integrals("--show" in sys.argv)
    print("All ten coefficient sequences and nine integral reductions verified.")
