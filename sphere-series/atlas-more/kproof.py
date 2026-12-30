"""Recovery of the K- summand from a sphere degree. Python + python-flint."""
from flint import fmpq_mpoly_ctx as Ctx, fmpq as Q, fmpq_poly as QP
from collections import defaultdict,Counter
from math import prod,gcd
import json,sys
from pathlib import Path
ctx=Ctx.get(('u','v','w','t','r'))
u,v,w,t,r=ctx.gens()
one=ctx.constant(1)
rel=r*r-2
a=1+r;h=r-1
def rd(f):return f%rel
def divided(polynomial,j,root):
    x=ctx.gens()[j]
    D={}
    for exp,b in polynomial.terms():
        e=list(exp);k=e[j];e[j]=0
        D.setdefault(k,{})[tuple(e)]=b
    Z=ctx.constant(0)
    for k,c in D.items():
        if k:
            Z+=ctx.from_dict(c)*sum(x**(k-1-i)*root**i for i in range(k))
    return rd(Z)
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*rd(a*det([row[:j]+row[j+1:] for row in M[1:]]))
               for j,a in enumerate(M[0]) if a)
def model():
    t0=rd((u-1)*(r*u-1-h*u*(u-1)*v))
    w0=rd((u-1)*(a-h*(u-1)*v))
    L=rd(1-2*h**2*(u-1)*v)
    H=rd(h*u*(u-1)*v**2+(2*u**2-(2+r)*u+1)*v-a**2*(u-1))
    A=u*(u-1)*H
    def B(W):return rd(1-4*h**3*v*W)
    def N(T,W):
        return rd(u**4*(T*v**2*(W**2-u**2*T)-(1-T)*W**2)+u*a**2*T*(1-T)**2*W)
    assert not rd(a*h-1)
    assert not rd(B(w0)-L*L)
    assert not rd(N(t0,w0)-(t0-1)*A*A)
    F=t-t0;G=w-w0
    Y=rd((t-1)*divided(N(t,w)*B(w),2,w0))
    S=rd((t-1)*L*A)
    M=rd((t-1)*L**2*divided(N(t,w0)-(t-1)*A**2,3,t0))
    assert not rd((t-1)*B(w)*N(t,w)-F*M-G*Y-S*S)
    return F,M,G,Y,S
def jac(verbose=False):
    V=model()
    A=[[f,u*f.derivative(0),v*f.derivative(1),w*f.derivative(2),f.derivative(3)] for f in V]
    J=det(A)
    if verbose:print('component sizes',list(map(len,V)),'J',len(J),flush=True)
    for (i,j,k,l,g),c in J.terms():
        if not (j-i-k)%2:yield (i-10,j-5,k-5,l,g),c
def mul(a,b):
    return [a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]]
def inv(a):
    d=a[0]*a[0]-2*a[1]*a[1]
    return [a[0]/d,-a[1]/d]
def power(pair,n):
    if n<0:return power(inv(pair),-n)
    v=[Q(1),Q(0)]
    for _ in range(n):v=mul(v,pair)
    return v
def moments(verbose=False):
    T=defaultdict(lambda:0);stats=Counter()
    for (i,j,k,l,g),p in jac(verbose):
        b=i%2
        a0=b+(j-i-k)//2
        c=(3*b-i)//2
        d=4*b-i-k
        x=l-a0+c-2;y=a0+2*b-2
        shifts=(a0+b+c+2,d+2,x,y,a0,b,c,d,x+y)
        # (1/2)_{j+2}/(1/2)_2 for the two denominators
        h0,h1=power([Q(1),Q(1)],2*b-3*d)
        coeff=p*Q(4)**d*Q(16,9)*(-1)**b
        T[shifts,g]+=coeff*h0
        T[shifts,1-g]+=coeff*h1*(1+g)
        stats[b]+=1
    T={a:b for a,b in T.items() if b}
    if verbose:
        print('invariants',stats,'grouped',len(T),'shifts',len(set(a for a,g in T)),flush=True)
        print('ranges',[(min(z),max(z)) for z in zip(*(a for a,g in T))])
    return T
D=(7,8,1,6,2,2,3,8,7)
def ratios(shifts):
    coef=Q(1);U=Counter()
    for j,(d,s) in enumerate(zip(D,shifts)):
        sign=1 if j<4 else -1
        coef*=Q(d)**(sign*s)
        for k in range(min(s,0),max(s,0)):
            a=Q(2*k+1+(j>=4),2*d)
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
    if verbose:print('unreduced denominator degree',sum(L.values()),flush=True)
    D0=pol(L);P=[QP([]),QP([])]
    for (s,g),c in T.items():
        f,B=U[s];P[g]+=pol(L+B)*(c*f)
    common=D0.gcd(P[0]).gcd(P[1])
    if verbose:print('numerator degrees',[u.degree() for u in P],'common',common.degree(),flush=True)
    return [u//common for u in P],D0//common
X=QP([0,1])

coefficients=[
    (1089493569731286720000,-770388291215262720000),
    (78113660141805095808000,-55234698789507164928000),
    (2424896736727374537062400,-1714660926214996001894400),
    (43251439415344065050112000,-30583386106631985755381760),
    (497395393572969260260294656,-351711655725980445380689920),
    (3928691615289190432837271552,-2778004482358521774003847168),
    (22154648880072406326793994240,-15665702457888896173438402560),
    (91368885544499041064831418368,-64607558557905215189364506624),
    (279330296823314903591924269056,-197516347074422015194007863296),
    (635975507431389555383476420608,-449702593972873293769073491968),
    (1073860049606128856484815044608,-759333723121154247120006414336),
    (1325173230357747293156420878336,-937038977432081385788807315456),
    (1160351293295847687640116625408,-820492268047448519302629556224),
    (682376441421236369237129297920,-482513009050557413994816077824),
    (241538565425143211511955587072,-170793557530075800046135148544),
    (38870969947816192566179659776,-27485926441382291538098257920),
]
def problem():
    def cycl(*ds):
        return sorted(Q(i,d) for d in ds for i in range(1,d) if gcd(i,d)==1)
    A=cycl(12,14,16);U=[Q(0)]*5+cycl(2,3,7,8)
    pc=[QP(list(u)) for u in zip(*coefficients)]
    q=[Q(160098549497856),Q(-113206770008064)]
    return A,U,pc,q,13212057600
def decide(P,D0,A,U,pc,q,C,deg=-4,verbose=True,den=None):
    a=pol(Counter(A));b=pol(Counter([v or Q(1) for v in U]))
    fac=pol(Counter([v for v in U if v]))
    h=[v*fac(0)*Q(2*deg,3*C) for v in pc]
    G=[u*fac-v*D0 for u,v in zip(P,h)];den0=D0*fac
    qinv=inv(q)
    if den is None:den=D0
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

def rates_and_bounds(A,U,pc,q,C):
    n=X
    assert len(A)==len(U)==18 and len(coefficients)==16
    assert C==2**23*3**2*5**2*7
    top=prod(d*n+Q(1,2)+i for d in D[:4] for i in range(d))
    bot=prod(d*n+1+i for d in D[4:] for i in range(d))
    g=prod(Q(d)**d for d in D[:4])/prod(Q(d)**d for d in D[4:])
    assert not rd(2**16*h**20*g-q[0]-r*q[1])
    assert not rd(h**20*2**18*27-q[0]-r*q[1])
    assert top*pol(Counter([v or Q(1) for v in U]))==bot*g*pol(Counter(A))
    assert all(a>0>b and a*a>2*b*b for a,b in coefficients)
    c,d=coefficients[0]
    assert c>Q(C,10) and (c-Q(C,10))**2<2*d*d<(c-Q(9*C,100))**2
    assert q[0]>0>q[1] and (q[0]-Q(4,25))**2<2*q[1]**2<q[0]**2
    B=pol(Counter([1+x for x in U]));L=pol(Counter(A))
    f,g=(a*B-5*b*L for a,b in zip(pc,mul(q,[a(X+1) for a in pc])))
    assert f.degree()==g.degree()==33
    assert all(f[i]<0<g[i] and f[i]**2<2*g[i]**2 for i in range(34))
    assert 3<4*9*Q(9,100) and 4*Q(22,7)**2*Q(1,10)*Q(5,4)<5
def nonvanishing(den):
    for f,e in den.factor()[1]:
        assert f.degree()==1
        root=-f[0]/f[1]
        assert root<0 or root.denominator!=1
def export(P,D0,N,E):
    def dump(vec):return [str(c) for c in vec.coeffs()]
    data={'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(p) for p in P],
          'T_denominator':dump(D0),'R_numerator':[dump(p) for p in N],'R_denominator':dump(E)}
    Path(__file__).with_name('K_minus_certificate.json').write_text(json.dumps(data,indent=2)+'\n')
def verify(verbose=True):
    assert __debug__
    args=problem()
    rates_and_bounds(*args)
    P,D0=rational(moments(verbose),verbose)
    result=decide(P,D0,*args,verbose=verbose)
    assert result is not None
    N,E=result
    assert tuple(u.degree() for u in [*P,D0,*N,E])==(53,53,49,33,33,29)
    nonvanishing(D0);nonvanishing(E)
    if '--export' in sys.argv:export(P,D0,N,E)
    if verbose:print('K- verified, degree -4. All computations exact.')
    return P,D0,N,E
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    verify()
