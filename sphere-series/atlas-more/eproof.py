"""Recover E from the split quartic on a torus. See E_zh.md."""
from emodel import *
from flint import fmpq_mat
from pathlib import Path
import json
def mul(a,b):return [a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]]
def inv(a):
    z=a[0]*a[0]-2*a[1]*a[1]
    return [a[0]/z,-a[1]/z]
def power(a,n):
    if n<0:return power(inv(a),-n)
    b=[Q(1),Q(0)]
    for k in range(n):b=mul(a,b)
    return b
def moments(verbose=False):
    J,red=jac(verbose)
    assert red==0
    T=defaultdict(lambda:0);stats=Counter()
    for (a,b,k,l,j),p in J.terms():
        if k%2:continue
        v=k//2-5-b
        h0,h1=power([Q(17,4),Q(3)],v+b-5)
        for m in range(a+1):
            x=l+a-2*m+b-3+v;y=b-a-3+3*v
            shifts=(v+2,2*v+b+1-m,x,y,2-m,0,v,v+b-5,v+4,x+y)
            coef=-p*Q((-1)**(a-m)*comb(a,m),24)
            T[shifts,j]+=coef*h0
            T[shifts,1-j]+=coef*h1*(j+1)
            stats[j]+=1
    T={k:x for k,x in T.items() if x}
    if verbose:
        print('terms',len(T),'sets',len({s for s,j in T}),dict(stats),flush=True)
        print('ranges',[(min(s),max(s)) for s in zip(*(s for s,m in T))])
    return T
slopes=(4,7,6,8,1,1,3,1,5,14)
def pol(B):
    return prod((QP([a,1])**b for a,b in B.items() if b),start=QP([1]))
def ratios(shifts):
    coef=Q(1);A=Counter()
    for j,(d,s) in enumerate(zip(slopes,shifts)):
        sign=1 if j<4 else -1
        coef*=Q(d)**(sign*s)
        for k in range(min(s,0),max(s,0)):
            a=Q(2*k+1+(j>=5),2*d)
            A[a]+=sign*(1 if s>0 else -1)
    return coef,A
def rational(T,verbose=True):
    U={s:ratios(s) for s,m in T}
    L=Counter()
    for f,B in U.values():L|=-B
    if verbose:print('unreduced denominator degree',sum(L.values()),flush=True)
    D0=pol(L);P=[QP([]),QP([])]
    for s,(f,B) in U.items():
        Ls=pol(L+B)*f
        for m in [0,1]:P[m]+=Ls*T.get((s,m),0)
    common=D0.gcd(P[0]).gcd(P[1])
    if verbose:print('numerator degrees',[u.degree() for u in P],'common',common.degree(),flush=True)
    return [u//common for u in P],D0//common
def cycl(*ds):
    return sorted(Q(j,d) for d in ds for j in range(1,d) if gcd(j,d)==1)
def data():
    A=cycl(4,8,12,16);U=cycl(2,3,5,7)
    f,B=ratios(slopes)
    assert pol(+B)==pol(Counter(A)) and pol(-B)==pol(Counter(U+[1]*5))
    q=[v*f/16 for v in power([Q(1),Q(1)],4)]
    assert f==Q(2**24*3**3,5**5*7**7)
    return A,U,q

def solve(verbose=True):
    tic=perf_counter()
    up,down,q=data()
    F,D=rational(moments(verbose),verbose)
    X=QP([0,1]);Xp=X+1
    A=pol(Counter(up));V=pol(Counter(down))
    B=Xp**5*V
    d=max(e.degree() for e in F);r=A.degree()
    Y=B*D(Xp);Z=D*D(Xp)*Xp**5
    J=mul(q,[A*D,QP([])])
    C=[[Z*X**j,QP([])] for j in range(r)]
    C+=[[J[0]*Xp**k-Y*X**k,J[1]*Xp**k] for k in range(1,d+1)]
    L=[x*Y for x in F]
    count=len(C)
    C+=[[b*2,a] for a,b in C]
    C.append(L)
    height=1+max(x.degree() for blocks in C for x in blocks)
    M=fmpq_mat([[col[h][j] for col in C] for h in range(2) for j in range(height)])
    if verbose:print('system',M.nrows(),M.ncols()-1,round(perf_counter()-tic,2),flush=True)
    M,rank=M.rref()
    assert rank==2*count and M[rank-1,rank-1]==1
    Y=[M[k,rank] for k in range(rank)]
    W=[QP(Y[k:k+r]) for k in (0,count)]
    N=[QP([0]+Y[k+r:k+count]) for k in (0,count)]
    for f,g,l,m in zip(F,W,N,mul(q,[v(Xp)*A for v in N])):
        assert not ((f+l)*B*D(Xp)-g*Z-m*D)
    common=D.gcd(N[0]).gcd(N[1])
    if verbose:print('rank',rank,'P deg', [v.degree() for v in W],'R deg',N[0].degree()-common.degree(),D.degree()-common.degree(),'elapsed',round(perf_counter()-tic,2))
    return [v/V(0) for v in W],F,D,[v//common for v in N],D//common


coeff=[
    (35118208125, -196661965500),
    (3396213651600, -13908921018300),
    (130162201946640, -425537917493760),
    (2552276409131520, -7318390882863168),
    (30108653272896000, -79759023306845184),
    (234691183705689088, -590829512430325760),
    (1278247322864115712, -3107947468421025792),
    (5031135607891443712, -11930304959055364096),
    (14585096166209617920, -33939709811932594176),
    (31387339467582603264, -71970603491523035136),
    (50027018919714226176, -113358994959473049600),
    (58260479171473965056, -130735209030992527360),
    (48162950064090644480, -107202957585835622400),
    (26760645299350274048, -59161826400816594944),
    (8957858566291587072, -19692148588604817408),
    (1364594043610202112, -2985910048565231616),
]

def gt(x,y):
    return (x>0 and (y>=0 or x*x>2*y*y)) or (y>0 and x<=0 and x*x<2*y*y)
def verify(verbose=True):
    P,F,B,N,E0=solve(verbose)
    A,U,q=data();M=3092376453120
    assert M==2**36*9*5
    assert P==[QP(list(v))*Q(-4,3*M) for v in zip(*coeff)]
    assert tuple(z.degree() for z in [*F,B,*N,E0])==(48,48,46,24,24,22)
    for den in (B,E0):
        for f,i in den.factor()[1]:
            assert f.degree()==1
            x=-f[0]/f[1]
            assert x.denominator!=1 or x<0
    a=pol(Counter(A));b=pol(Counter([1+z for z in U]+[1]*5))
    S=[QP(list(v)) for v in zip(*coeff)]
    X=QP([0,1])
    L=mul(q,[z(X+1) for z in S])
    for z in (1,-1):
        C=-M*z
        assert gt(q[0],z*q[1]) and gt(1-q[0],-z*q[1])
        assert all(gt(Q(x,C),Q(z*y,C)) for x,y in coeff)
        f,g=[(2*x*b-5*y*a)/C for x,y in zip(S,L)]
        assert f.degree()==33 and all(gt(f[j],z*g[j]) for j in range(34))
        x,y=[p(0)/C for p in S]
        u,v=[p(0)*a(0)/(C*b(0)) for p in L]
        assert gt(x-Q(7,100),z*y)
        assert gt(Q(12,100)-x-5*u/3,-z*(y+5*v/3))
    assert 1<18*Q(7,100) and 2*Q(22,7)**2*Q(12,100)<3
    if '--export' in sys.argv:
        def dump(p):return [str(v) for v in p.coeffs()]
        data0={'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(p) for p in F],
            'T_denominator':dump(B),'R_numerator':[dump(p) for p in N],'R_denominator':dump(E0)}
        Path(__file__).with_name('E_certificate.json').write_text(json.dumps(data0,indent=2)+'\n')
    if verbose:print('E+ and E- verified, degrees 2 and -2.')
    return F,B,N,E0
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    verify()
