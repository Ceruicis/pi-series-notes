"""Sphere certificate for formula A. All algebra takes place in Q(sqrt(2)).
The trace over the cubic is computed by coefficient extraction, without
using numerical roots, symbolic branches or a choice of cuts.
"""
from flint import fmpq_mpoly_ctx as Ring,fmpq as Q,fmpq_poly as QP
from math import prod
from pathlib import Path
from collections import defaultdict,Counter
import json
import sys
ctx=Ring.get(('m','p','j','v','u','b','r'))
m,p,j,v,u,b,r=ctx.gens()
one=ctx.constant(1)
d=3-2*r
delta=17-12*r
kappa=(577-408*r)/4
phi=m**3+(d-1)*m**2+(2*d-4*p)*m+4*p
def rd(x):
    return (x%phi)%(p*j-1)%(r*r-2)
def geom():
    assert not rd(d*d-delta) and not rd(delta*delta-4*kappa)
    im=rd(-j*(m*m+(d-1)*m+2*d-4*p)/4)
    assert not rd(m*im-1)
    w=rd(4*p*im**2-1)
    R=rd(1-j*m*m/4)
    assert not rd(R*(w+1)-w)
    assert not rd(w*m*(m-1)-d*(m+2))
    assert not rd(4*p**2*R**2-p*w+delta*(1-p))
    l=1-v
    U=rd(R*((3-w)*l-4*(1-p)))
    B=rd(delta*j*w*l+4*v*w*R*R)
    A=rd(delta*p/2+(p*w-delta/2)*v)
    T=rd(4*(1-p)+(w-1)*l)
    assert not rd(p**3*B*v+kappa*(p-v)**2-A**2)
    assert not rd((1-p)*(U**2-B*l**2)+(p-v)*R**2*T**2)
    assert not rd((l-U)*w**2-(1+w)*(1-p)*B)
    L=rd(m*B*(p-v)*A*T/2)
    return U,B,L
def factor():
    U,B,L=geom()
    l=1-v
    def T(u,b):return rd(-p*b*(p-v)*(p**3*b*v+kappa*(p-v)**2)*(u**2-b*l**2)*(l-u))
    F=u-U
    G=b-B
    # first divide T(u,b)-T(U,b) by u-U, then divide T(U,b)-T(U,B) by b-B
    M=rd(-p*b*(p-v)*(p**3*b*v+kappa*(p-v)**2)*(l*(u+U)-(u*u+u*U+U*U)+b*l*l))
    A=p**3*v;C=kappa*(p-v)**2
    N=rd(-p*(p-v)*(l-U)*(C*U**2+(A*U**2-C*l**2)*(b+B)-A*l**2*(b*b+b*B+B*B)))
    assert not rd(T(u,b)-F*M-G*N-L*L)
    return F,M,G,N,L
def det(a):
    if len(a)==1:return a[0][0]
    # force a sparse row first
    i=min(range(len(a)),key=lambda k:sum(bool(t)for t in a[k]))
    sub=a[:i]+a[i+1:]
    return rd(sum((-1)**(i+h)*t*det([z[:h]+z[h+1:]for z in sub]) for h,t in enumerate(a[i])if t))
def jac(verbose=False):
    y=factor()
    if verbose:print('sizes',list(map(len,y)),flush=True)
    fm=phi.derivative(0)
    z=[]
    for f in y:
        a=rd(fm*(p*f.derivative(1)-j*f.derivative(2))+4*p*(m-1)*f.derivative(0))
        z.append([f,u*f.derivative(4),b*f.derivative(5),v*f.derivative(3),a])
    D=det(z)
    if verbose:print('det',len(D),flush=True)
    for (mm,h,k,t,l,i,g),q in D.terms():
        if mm==2:
            yield (h-k-10,t,l-5,i-5,g),q
def H(a):
    if a<0:return Q((-1)**(-a))/H(-a)
    return prod((Q(2*i+1,2)for i in range(a)),start=Q(1))
# Order of the six rising factorials and five factorials after extraction.
width=(1,1,2,2,2,1,1,1,2,2,3)
def moments(verbose=False):
    T=defaultdict(lambda:Q(0))
    for (a,t,l,k,g),c in jac(verbose):
        shifts=(2,2-k,2-l-2*k,7-a-t-l,-2,2-a,0,-k,-l-2*k,5-a-t,-a)
        T[shifts,g]-=Q(64,27)*c/H(2-l)
    T={key:c for key,c in T.items() if c}
    if verbose:
        print('trace',len(T),'ranges',[(min(z),max(z)) for z in zip(*(a for a,g in T))],flush=True)
    return T
def ratios(shifts):
    f=Q(1);U=Counter()
    for i,(d,s)in enumerate(zip(width,shifts)):
        e=1 if i<6 else -1
        f*=Q(d)**(e*s)
        for j in range(min(s,0),max(s,0)):
            U[Q(2*j+1+(i>=6),2*d)]+=e*(1 if s>0 else -1)
    return f,U
def pol(A):
    return prod((QP([a,1])**b for a,b in A.items() if b),start=QP([1]))
def rational(T,verbose=False):
    W={s:ratios(s)for s,g in T};L=Counter()
    for f,u0 in W.values():L|=-u0
    D=pol(L);P=[QP([]),QP([])]
    for (s,g),c in T.items():
        f,B=W[s]
        P[g]+=pol(L+B)*(c*f)
    e=D.gcd(P[0]).gcd(P[1])
    if verbose:print('raw',D.degree(),'gcd',e.degree(),'num',[f.degree()for f in P],flush=True)
    return [v//e for v in P],D//e

coefficients=[(-585,432),(-7860,6024),(-37584,31008),(-75904,67200),(-54272,50176)]
q=[Q(-577,27),Q(136,9)]
A=[Q(1,4),Q(3,4)]*3+[Q(1,2)]
U=[Q(1,3),Q(2,3)]
X=QP([0,1])
def mul(z,w):
    a,b=z;c,d=w
    return [a*c+2*b*d,a*d+b*c]
def inverse(z):
    a,b=z
    return [a/(a*a-2*b*b),-b/(a*a-2*b*b)]
def regular(den):
    for f,mult in den.factor()[1]:
        assert f.degree()==1
        t=-f[0]/f[1]
        assert t<0 or t.denominator!=1
def bounds():
    assert not rd(4*kappa+27*(q[0]+r*q[1]))
    assert (577-Q(1,1024))**2<2*408**2<577**2
    assert 27*1024>20000 and Q(32*64*3,2*4096)<1
    for a,b0 in coefficients:assert a<0<b0 and a*a<2*b0*b0
    a,b0=coefficients[0]
    assert (25-a)**2<2*b0*b0<(26-a)**2
    a,b0=map(sum,zip(*coefficients))
    assert a<43000 and 2*b0*b0<(43000-a)**2
    assert 25-Q(43000,20000)>22 and 9*22>128 and 10*26<128*3
    top=prod(h*X+Q(1,2)+t for h in width[:6] for t in range(h))
    bot=prod(h*X+1+t for h in width[6:] for t in range(h))
    assert 27*top*pol(Counter(U+[1]*5))==4*bot*pol(Counter(A))
def solve(P,D,mult=Q(-1,192),verbose=False):
    # T - mult*P_A/h = q*A/B R(n+1)-R(n), R(0)=0.
    a=pol(Counter(A));b=pol(Counter(U+[1]*5))
    h=(3*X+1)*(3*X+2)/2
    C=[QP(list(v))*mult for v in zip(*coefficients)]
    G=[f*h-w*D for f,w in zip(P,C)]
    D0=D*h
    z=inverse(q);R=[QP([]),QP([])];V=[Q(0),Q(0)];basis=QP([1])
    for i in range(43):
        R=[u+basis*((v*D(i)-u(i))/basis(i)) for u,v in zip(R,V)]
        V=mul(z,[(f(i)/D0(i)+v)*b(i)/a(i) for f,v in zip(G,V)])
        basis*=X-i
    # Clearing denominators proves the identity for all n, independently of interpolation.
    W=mul(q,[a*f(X+1) for f in R])
    diff=[g*b*D*D(X+1)-D0*(w*D-b*D(X+1)*f)for g,w,f in zip(G,W,R)]
    if verbose:print('cleared polynomial differences:',diff,flush=True)
    assert not any(diff) and all(f(0)==0 for f in R)
    common=D.gcd(R[0]).gcd(R[1])
    return [f//common for f in R],D//common
def export(P,D0,N,E):
    def dump(vec):return [str(c)for c in vec.coeffs()]
    data={'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(f)for f in P],
          'T_denominator':dump(D0),'R_numerator':[dump(f)for f in N],'R_denominator':dump(E)}
    Path(__file__).with_name('A_certificate.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
def verify(verbose=True):
    assert __debug__
    bounds()
    t=moments(verbose)
    assert len(t)==3919
    P,D0=rational(t,verbose)
    N,E=solve(P,D0,verbose=verbose)
    assert tuple(u.degree() for u in [*P,D0,*N,E])==(42,42,34,36,36,28)
    regular(D0);regular(E)
    if '--export' in sys.argv:export(P,D0,N,E)
    if verbose:print('A verified. Degree 2, constant 256. All computations exact.')
    return P,D0,N,E
if __name__=='__main__':
    if not __debug__:raise SystemExit('Use Python with assertions enabled.')
    verify()
