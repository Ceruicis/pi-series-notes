"""Exact calculation of the S^4 differential and its constant terms for T24a."""
from flint import fmpq_mpoly_ctx as Ctx, fmpq as Q, fmpq_poly as QP
from collections import defaultdict,Counter
from math import prod,gcd,comb
import json,sys
from pathlib import Path
ctx=Ctx.get(('m','v','w','t','r'))
m,v,w,t,r=ctx.gens()
one=ctx.constant(1)
rel=r*r-2
h=(17-12*r)/16
u=(1+v)/2; z=-2*m*m
def rd(f):return f%rel
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*rd(a*det([row[:j]+row[j+1:] for row in M[1:]]))
               for j,a in enumerate(M[0]) if a)
def model():
    F=(v+1)*m**2+m*(1-r*u)+(3-2*r)/4
    Fbar=F-2*m*(1-r*u)
    H=z*((1-u)*v/2-z*u*u)
    assert not rd(h-H-F*Fbar)
    A=v*(t-1)-z*t;B=v*t;D=v**3*t*(t-1)**2
    w0=v*(1-u*u)*t-2*u*u*(1-u)
    j=u*(v*t-u)*(v*t+2-2*u)
    assert not ((w0-D)*(B-w0)+j*j)
    L=(1-u)*v*(1-t)/2+z*(u*u-(u*u+u-1)*t)
    assert not (z**3*A*w0+H**2*(t-1)**2-z**2*L**2)
    N=rd(z**3*A*w+h*h*(t-1)**2)
    D0=-N*(w-D)*(B-w)
    G=w-w0
    M=rd(Fbar*j**2*(h+H)*(t-1)**2)
    Y=-N*(B+D-w-w0)+z**3*A*j*j
    S=z*j*L
    assert not rd(D0-F*M-G*Y-S**2)
    return F,M,G,Y,S
def jac(verbose=False):
    V=model()
    A=[[a,m*a.derivative(0),v*a.derivative(1),w*a.derivative(2),a.derivative(3)] for a in V]
    J=det(A)
    if verbose:print('component sizes',list(map(len,V)),'J',len(J))
    for (i,j,k,l,g),c in J.terms():
        if i%2:yield (i-15,j-5,k-5,l,g),-c/32
def moments(verbose=False):
    T=defaultdict(lambda:0);stats=Counter()
    hh=rd(h*h);h0,h1=hh[(0,0,0,0,0)],hh[(0,0,0,0,1)]
    for (i,j,k,l,g),c in jac(verbose):
        e=(i//2+j+k)%2
        b=3*e-i//2
        f=(5*e-j-k-i//2)//2
        d=e+f-k
        x=l+b+f-d-2;y=e-b+2*f-2
        shifts=(e+b+2,f+2,d+2,x,y,e,b,f,d,x+y)
        # Powers of (-2)^b and (-1)^(e-b) combine to (-1)^e 2^b.
        coeff=c*Q(2)**(-i//2)*Q(64,27)*(-1)**e
        if e:
            T[shifts,g]+=coeff*h0
            T[shifts,1-g]+=coeff*h1*(1+g)
        else:T[shifts,g]+=coeff
        stats[e]+=1
    T={a:b for a,b in T.items() if b}
    if verbose:
        print('invariants',stats,'grouped',len(T),'shifts',len(set(a for a,g in T)))
        print('ranges',[(min(z),max(z)) for z in zip(*(a for a,g in T))])
    return T
D=(8,5,7,4,6,2,6,5,7,10)
def ratios(shifts):
    coef=Q(1);U=Counter()
    for j,(d,s) in enumerate(zip(D,shifts)):
        sign=1 if j<5 else -1
        coef*=Q(d)**(sign*s)
        for k in range(min(s,0),max(s,0)):
            a=Q(2*k+1+(j>=5),2*d)
            U[a]+=sign*(1 if s>0 else -1)
    return coef,U
def lcden(Z):
    L=Counter()
    for a in Z:L|=-a
    return L
def pol(A):
    return prod((QP([a,1])**b for a,b in A.items() if b),start=QP([1]))
def rational(T,verbose=False):
    U={s:ratios(s) for s,g in T}
    L=lcden(b for a,b in U.values())
    if verbose:print('unreduced denominator degree',sum(L.values()))
    D0=pol(L);P=[QP([]),QP([])]
    for (s,g),c in T.items():
        f,B=U[s];P[g]+=pol(L+B)*(c*f)
    common=D0.gcd(P[0]).gcd(P[1])
    if verbose:print('numerator degrees',[u.degree() for u in P],'common',common.degree())
    return [u//common for u in P],D0//common
def mul(a,b):
    return [a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]]
def inv(a):
    d=a[0]*a[0]-2*a[1]*a[1]
    return [a[0]/d,-a[1]/d]
X=QP([0,1])
def decide(P,D0,A,U,pc,q,C,deg=2,verbose=True,den=None):
    a=pol(Counter(A));b=pol(Counter([v or Q(1) for v in U]))
    fac=pol(Counter([v for v in U if v]))
    h=mul(pc,[Q(0),Q(8*deg,3*int(C))])
    h=[v*fac(0) for v in h]
    G=[u*fac-v*D0 for u,v in zip(P,h)];den0=D0*fac
    qinv=inv(q)
    if den is None:den=D0
    # Reconstruct N(j) given the desired N(0)=0.
    N=[QP([]),QP([])];base=QP([1]);v=[Q(0),Q(0)]
    for j in range(den.degree()+9):
        delta=[(x*den(j)-u(j))/base(j) for x,u in zip(v,N)]
        N=[n+base*z for n,z in zip(N,delta)];base*=X-j
        v=mul(qinv,[(f(j)/den0(j)+x)*b(j)/a(j) for f,x in zip(G,v)])
    W=mul(q,[a*e(X+1) for e in N]);assert not any(f(0) for f in N)
    res=[g*b*den(X+1)*den-den0*(w*den-b*den(X+1)*f) for g,w,f in zip(G,W,N)]
    if verbose:print('degrees',den.degree(),[n.degree() for n in N],'remainder',[r.degree() for r in res])
    if not any(res):
        common=den.gcd(N[0]).gcd(N[1]);den=den//common;N=[n//common for n in N]
        if verbose:print('success',den.degree(),'degrees after reduction',[u.degree() for u in N])
        return N,den
coefficients=[
    (-916711552257125625,7617667379689867500),
    (58653622887433323750,784158534455816520000),
    (9598683214135299330000,35950555169585578206000),
    (406707570104926979206800,935199013680964129536000),
    (9250947855836671435807536,15684353739388206276708672),
    (135954538978691705963354208,183439010260049846518459392),
    (1408920204706057162975929472,1574301583317327198223122688),
    (10829870165680034860968150016,10259428490707718535165386752),
    (63762947183806270274453004288,51974801733661452502876090368),
    (293752554675021219082260144128,208000496623722916576928301056),
    (1073984323441082549450401808384,664520011144770743492324556800),
    (3143729240555163951549536796672,1705168915967750814996643184640),
    (7400513934116879799034660782080,3522036657992988783806652612608),
    (14017261844371359984011756699648,5846574280866506753754074710016),
    (21286503858700992537094621495296,7756209597566280497294796128256),
    (25705696609250927646959026044928,8137976329704391638096013164544),
    (24339806177135861020141249626112,6641384887529756798332344205312),
    (17668655088367261411311624388608,4108769378407806970455876698112),
    (9487076511243193342365215490048,1851172568781628975466630086656),
    (3548139115873768976791722000384,568421117217634379021275889664),
    (824847762431222187446117597184,105137015031855663589820989440),
    (89713040172935835434990174208,8671227958287122613638529024),
]
def problem():
    def cycl(*ds):
        return sorted(Q(i,d) for d in ds for i in range(1,d) if gcd(i,d)==1)
    A=cycl(4,8,12,14,16);U=[Q(0)]*5+cycl(2,3,5,5,6,7)
    pc=[QP(list(u)) for u in zip(*coefficients)]
    q=[Q(10653712,5**10),Q(-7533312,5**10)]
    return A,U,pc,q,2**57*27*25

def rates_and_bounds(A,U,pc,q,C):
    # Recover the unshifted kernel from its recurrence.
    n=QP([0,1])
    assert len(A)==len(U)==24 and len(coefficients)==22
    top=prod(d*n+Q(1,2)+i for d in D[:5] for i in range(d))
    bot=prod(d*n+1+i for d in D[5:] for i in range(d))
    g=prod(Q(d)**d for d in D[:5])/prod(Q(d)**d for d in D[5:])
    assert not rd(h**4*g-q[0]-r*q[1])
    assert not rd((r-1)**16*Q(16,5**10)-q[0]-r*q[1])
    assert top*pol(Counter([v or Q(1) for v in U]))==bot*g*pol(Counter(A))
    assert (Q(7,5)**2<2<Q(10,7)**2 and Q(71,50)**2>2)
    assert Q(1,10)<(pc[0](0)+Q(7,5)*pc[1](0))/C
    assert (pc[0](0)+Q(10,7)*pc[1](0))/C<Q(103,1000)
    assert all(a>0 and b>0 for a,b in coefficients[1:])
    assert sum(abs(a)+2*abs(b) for a,b in coefficients) < 3*10**12*C
    assert sum(t<Q(1,2) for t in A)==12
    assert Q(16,5**10)*Q(21,50)**16<Q(2,10**12)
    tail=Q(6,4096)/(1-Q(2**22,10**12))
    assert tail<Q(2,1000)
    assert 1<2*3**2*Q(1,10) and 2*Q(22,7)**2*Q(105,1000)<3
def nonvanishing(den):
    # No poles on the nonnegative integers.
    for f,e in den.factor()[1]:
        assert f.degree()==1
        root=-f[0]/f[1]
        assert root<0 or root.denominator!=1
def export(P,D0,N,E):
    def dump(vec):return [str(c) for c in vec.coeffs()]
    data={'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(p) for p in P],
          'T_denominator':dump(D0),'R_numerator':[dump(p) for p in N],'R_denominator':dump(E)}
    Path(__file__).with_name('T24a_certificate.json').write_text(json.dumps(data,indent=2)+'\n')
def verify(verbose=True):
    assert __debug__
    args=problem()
    rates_and_bounds(*args)
    P,D0=rational(moments(verbose),verbose)
    result=decide(P,D0,*args,verbose=verbose)
    assert result is not None
    N,E=result
    assert tuple(u.degree() for u in [*P,D0,*N,E])==(64,64,59,36,36,31)
    nonvanishing(D0);nonvanishing(E)
    if '--export' in sys.argv:export(P,D0,N,E)
    if verbose:print('T24a verified, degree 2. All computations exact.')
    return P,D0,N,E
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    verify()
