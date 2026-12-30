"""A six-sphere suspension certificate for N+ and N-.
Coordinates are (p,v,z,h,j,t,r), where r denotes sqrt(2) and t is the
additional variable. All polynomials are integral until the angular moments.
"""
from flint import fmpz_mpoly_ctx as Ring,fmpq as Q,fmpq_poly as QP
from math import prod,factorial
from pathlib import Path
from collections import defaultdict,Counter
import json
ctx=Ring.get(('p','v','z','h','j','t','r'))
p,v,z,h,j,t,r=ctx.gens()
one=ctx.constant(1)
sigma=3-2*r
def rd(x):return x%(r*r-2)
def model():
    ell=1-v
    a=1+p*(p+2)**2*ell
    b=1+p*(p+2)*ell
    Z=(p+1)*(p+2)
    H=(p+2)**2*a
    J=(p+2)**2*b**2
    q=(p+r)*(p+2)*b
    F,G,K=z-Z,h-H,j-J
    D=j*(z-sigma*p)
    R=(j-v*z)*(j-h)+p**2*ell*v*h**2-z**5*p**2*ell**3
    assert not rd(J*(Z-sigma*p)-q*q)
    assert (J-v*Z)*(J-H)+p**2*ell*v*H**2-Z**5*p**2*ell**3==0
    U=-v*(j-h)-p**2*ell**3*sum(z**e*Z**(4-e)for e in range(5))
    V=p**2*ell*v*(h+H)-(j-v*Z)
    W=j+J-v*Z-H
    M=j+t*U
    N=t*V
    L=Z-sigma*p+t*W
    assert not rd(D+t*R-q*q-F*M-G*N-K*L)
    return F,M,G,N,K,L,q
def det(rows):
    if not rows:return one
    i=min(range(len(rows)),key=lambda a:sum(bool(q)for q in rows[a]))
    sub=rows[:i]+rows[i+1:]
    return sum(((-1)**(i+h)*w*det([s[:h]+s[h+1:]for s in sub])for h,w in enumerate(rows[i])if w),start=one*0)
def jac(verbose=False):
    vec=model()
    if verbose:print('sizes',list(map(len,vec)),flush=True)
    A=[[f]+[x*f.derivative(i)for i,x in enumerate((p,v,z,h,j))]+[f.derivative(5)]for f in vec]
    D=rd(det(A))
    if verbose:print('det',len(D),flush=True)
    return D
def H(a):
    if a<0:return Q((-1)**(-a))/H(-a)
    return prod((Q(2*i+1,2)for i in range(a)),start=Q(1))
def mul(q,w):
    a,b=q;c,d=w
    return [a*c+2*b*d,a*d+b*c]
def inverse(z):
    a,b=z
    return [a/(a*a-2*b*b),-b/(a*a-2*b*b)]
width=(6,5,8,7,4,1,3,6,2,7,9,10)
def moments(verbose=False):
    T=defaultdict(lambda:Q(0))
    W=[[1,0]]
    for i in range(5):W.append(mul(W[-1],[3,-2]))
    for (x,y,c,d,e,k,g),coef in jac(verbose).terms():
        assert k<=2
        A=x-2*k-3;B=y-k-1;G=d-2*k-3;I=d+e-k-5;E=c+d+e-7
        m=next(i for i in range(6)if not(i+A)%2 and not(E-i)%3)
        a=(m+A)//2;b=(E-m)//3
        X=-b;Y=-I+a-2*b;V=-B-I+a-3*b;U=-G+2*a-2*b
        mu=I+2*b+1;nu=k+1+a+2*b;om=-a-1
        shifts=(m+2-k,X+Y+mu+k,V+nu,U+om,-mu,-nu,-om,m,X,Y,V,U)
        sign=(-1)**((I+a+mu+nu+om)%2)
        w=sign*Q(coef)*(Q(4,5),Q(8,15),Q(32,15))[k]/(factorial(k)*H(2-k))
        for i,n in enumerate(mul(W[m],[1-g,g])):
            if n:T[shifts,i]+=w*n
    T={key:c for key,c in T.items()if c}
    if verbose:print('moments',len(T),'ranges',[(min(z),max(z))for z in zip(*(a for a,g in T))],flush=True)
    return T
def ratios(shifts):
    f=Q(1);U=Counter()
    for i,(d,s)in enumerate(zip(width,shifts)):
        e=1 if i<7 else -1
        f*=Q(d)**(e*s)
        for a in range(min(s,0),max(s,0)):
            U[Q(2*a+1+(i>=7),2*d)]+=e*(1 if s>0 else -1)
    return f,U
def pol(A):
    return prod((QP([a,1])**b for a,b in A.items() if b),start=QP([1]))
def rational(T,verbose=False):
    W={s:ratios(s)for s in set(s for s,g in T)};L=Counter()
    for f,u in W.values():L|=-u
    D=pol(L);P=[QP([]),QP([])]
    for s,(f,B)in W.items():
        v=pol(L+B)
        for g in (0,1):
            if (s,g)in T:P[g]+=v*(T[s,g]*f)
    e=D.gcd(P[0]).gcd(P[1])
    if verbose:print('raw',D.degree(),'gcd',e.degree(),'num',[f.degree()for f in P],flush=True)
    return [v//e for v in P],D//e
def phi(*ds):
    from math import gcd
    return [Q(a,d) for d in ds for a in range(1,d) if gcd(a,d)==1]
A=phi(2,4,8,12,14,16)
U=phi(3,3,5,7,9)
q=[Q(-20553138176,44840334375),Q(322961408,996451875)]
scale=3830311483078606848000
coefficients=[
    (-645505268520031920000,749158238715606720000),
    (-55576887323963477472000,72738170988543732672000),
    (-2127797104214070326822400,3202713568003771650124800),
    (-49003938874946681358474240,84108018617046540500613120),
    (-769572997520495823017330688,1480646760907257825838903296),
    (-8822990285360734833102213120,18682192429698884380944998400),
    (-77017336874455338366522695680,176439161682719703975846297600),
    (-526263342454713732431845081088,1285023501802655337829813616640),
    (-2868609401714543085644701106176,7371568877260858115415442391040),
    (-12636860742407662945857015382016,33813438072561856617667210248192),
    (-45382371914651529323609231196160,125334421956415327091049404301312),
    (-133575217596547082089090443640832,377993914598451338412947096469504),
    (-322999206493300847457465572261888,930975878539564828880905489612800),
    (-641456197188112112765421337182208,1873896048658494181409627295449088),
    (-1042888166337720701322406494470144,3075378630504519981158797399818240),
    (-1379175948925233481430897306632192,4091771623002166836980612314693632),
    (-1468139579793883125789438418878464,4370074106266498776515633800544256),
    (-1238131232107145897172901021351936,3689100792011963865342296130060288),
    (-807629438430320416855075672031232,2404179930916185601647133530783744),
    (-392667034015710017262280400437248,1165961481080841956644479307874304),
    (-133866131088269976506921788637184,395958738552427350543310843281408),
    (-28533928788959988696356298424320,83977946965947112604329398239232),
    (-2860262494630912131120217718784,8367836101437535138485689647104),
]
X=QP([0,1])
fa=pol(Counter(A))
fb=pol(Counter(U+[1]*5))
h0=pol(Counter(U))
h0=h0/h0(0)
weight=[QP(list(t))for t in zip(*coefficients)]
def solve(P,D,verbose=False):
    # T - P_N/(scale*h0) = q*fa/fb R(n+1)-R(n).
    W=[a*h0-b*D/scale for a,b in zip(P,weight)]
    D0=D*h0
    z=inverse(q);R=[QP([]),QP([])];V=[Q(0),Q(0)];basis=QP([1])
    for i in range(D.degree()+3):
        R=[u+basis*((v*D(i)-u(i))/basis(i)) for u,v in zip(R,V)]
        V=mul(z,[(f(i)/D0(i)+v)*fb(i)/fa(i)for f,v in zip(W,V)])
        basis*=X-i
    L=mul(q,[fa*f(X+1)for f in R])
    diff=[d*fb*D*D(X+1)-D0*(w*D-fb*D(X+1)*f)for d,w,f in zip(W,L,R)]
    if verbose:print('cleared polynomial differences',diff,flush=True)
    assert not any(diff) and all(f(0)==0 for f in R)
    g=D.gcd(R[0]).gcd(R[1])
    return [f//g for f in R],D//g
def sgn(a,b):
    # sign of a+b sqrt(2)
    if a<0:return -sgn(-a,-b)
    if a==0:return int(b>0)-int(b<0)
    return 1 if b>=0 or a*a>2*b*b else -1
def degrees(verbose=False):
    assert len(A)==25 and len(U)==20 and len(coefficients)==23
    # Check the raw gamma step before and after cancellation.
    n=prod(d*X+Q(1,2)+i for d in width[:7]for i in range(d))
    d=prod(d*X+1+i for d in width[7:]for i in range(d))
    w=[-1,0]
    for i in range(6):w=mul(w,[3,-2])
    assert all(c*n*fb==b*fa*d for c,b in zip(w,q))
    den=fb*h0(X+1)/h0
    assert den==prod(X+1+j for j in U+[0]*5)
    diff=[v*den+u for v,u in zip(weight,mul(q,[a(X+1)*fa for a in weight]))]
    for e in (1,-1):
        assert sgn(q[0],e*q[1])==-1 and sgn(q[0]+1,e*q[1])==1
        # Both P and the first-decrease test have strict coefficient signs.
        for V in (weight,diff):
            assert all(sgn(V[0][i],e*V[1][i])==e for i in range(V[0].degree()+1))
    term=[Q(15,4*scale),Q(0)];S=[Q(0),Q(0)]
    for i in range(22):
        S=[x+y for x,y in zip(S,mul(term,[v(i)for v in weight]))]
        term=mul(q,[v*fa(i)/den(i)for v in term])
        if i in (20,21):
            for e in (1,-1):
                target=4 if e==1 else -12
                for pi2 in (Q(49,5),Q(10)):
                    a,b=pi2*S[0]-target,pi2*S[1]*e
                    assert sgn(a+Q(1,2),b)>0 and sgn(a-Q(1,2),b)<0
    if verbose:print('signed degrees: 4, -12',flush=True)
def export(T,D,R,E):
    def dump(x):return [str(a)for a in x.coeffs()]
    data={'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(f)for f in T],
          'T_denominator':dump(D),'R_numerator':[dump(f)for f in R],'R_denominator':dump(E)}
    Path(__file__).with_name('N_certificate.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
def verify(verbose=True):
    if not __debug__:raise SystemExit('Run with assertions enabled.')
    T,D=rational(moments(verbose),verbose)
    R,E=solve(T,D,verbose)
    for den in (D,E):
        for f,e in den.factor()[1]:
            assert f.degree()==1
            u=-f[0]/f[1];assert u<0 or u.denominator!=1
    if verbose:print('degrees of T and R:',T[0].degree(),D.degree(),R[0].degree(),E.degree())
    degrees(verbose)
    export(T,D,R,E)
if __name__=='__main__':verify()
