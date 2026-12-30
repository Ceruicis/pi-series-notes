"""Recover G and J in Q(sqrt(2)) from the double cover in gjmodel.py."""
from gjmodel import jac, Q, QP, prod, perf_counter, sys
from collections import Counter,defaultdict
from math import gcd,lcm
from flint import fmpq_mat
from pathlib import Path
import json

def mul(a,b):return [a[0]*b[0]+2*a[1]*b[1],a[0]*b[1]+a[1]*b[0]]
def inv(a):
    d=a[0]*a[0]-2*a[1]*a[1]
    return [a[0]/d,-a[1]/d]
def power(a,n):
    if n<0:return power(inv(a),-n)
    b=[Q(1),Q(0)]
    for i in range(n):b=mul(a,b)
    return b
def moments(i,verbose=True):
    J,k=jac(i,verbose)
    e=(3-i)//2
    assert k==2
    T=defaultdict(lambda:0)
    rate=power([Q(-2),Q(2)],5)
    C=[Q(-3,8),Q(-1,4)] # -w^2/8
    for (I,L,K,R,m),a0 in J.terms():
        d=25-K-2*(L-I)
        total=(i*d)%8
        a=(i*total-d)//8
        b=total-a
        X=I+(1+e)*a+(e-1)*b
        Y=L-10-2*a-X
        assert K-5+a+b+2*Y==0
        x=R+X+k-8;y=-Y-7
        t=X+a-3;u=7-k-X+b
        v=-Y-3;w=b-a-2
        shifts=(a+b+2,x,y,t,u,v,w,a,b,x+y,t+u,v+w)
        h0,h1=mul(rate,power(C,-Y))
        a0*=Q(4,3)
        T[shifts,m]+=a0*h0
        T[shifts,1-m]+=a0*h1*(1+m)
    T={a:b for a,b in T.items() if b}
    if verbose:
        print('terms',len(T),'sets',len({s for s,m in T}),flush=True)
        print('ranges',[(min(s),max(s)) for s in zip(*(s for s,m in T))])
    return T
def slopes(i):
    return (8,4-2*i,4,4-i,4+i,4,8-2*i,i,8-i,8-2*i,8,12-2*i)
def pol(B):
    return prod((QP([a,1])**b for a,b in B.items() if b),start=QP([1]))
def ratios(i,shifts):
    coef=Q(1);A=Counter()
    for j,(d,s) in enumerate(zip(slopes(i),shifts)):
        sign=1 if j<7 else -1
        coef*=Q(d)**(sign*s)
        for k in range(min(s,0),max(s,0)):
            a=Q(2*k+1+(j>=7),2*d)
            A[a]+=sign*(1 if s>0 else -1)
    return coef,A
def rational(i,T,verbose=True):
    U={s:ratios(i,s) for s,m in T}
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
def data(i):
    if i==1:
        A=cycl(4,8,12,16);U=cycl(2,3,5,7)
    else:
        A=cycl(8,14,16);U=cycl(2,3,3,4,5,6)
    g=prod(Q(a)**a for a in slopes(i)[:7])/prod(Q(a)**a for a in slopes(i)[7:])
    c=[Q(3,8),Q(1,4)]
    q=[g*x for x in power(c,4)]
    f,B=ratios(i,slopes(i))
    assert pol(+B)==pol(Counter(A)) and pol(-B)==pol(Counter(U+[1]*5)) and f==g
    return A,U,q
def solve(i,verbose=True):
    tic=perf_counter()
    up,down,q=data(i)
    F,D=rational(i,moments(i,verbose),verbose)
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
    if verbose:print('system',i,M.nrows(),M.ncols()-1,round(perf_counter()-tic,2),flush=True)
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

def gt(x,y):
    # sign test on x+y sqrt(2)
    return (x>0 and (y>=0 or x*x>2*y*y)) or (y>0 and x<=0 and x*x<2*y*y)
def bounds(i,coeff):
    X=QP([0,1])
    A,U,q=data(i)
    a=pol(Counter(A));b=pol(Counter([1+f for f in U]+[1]*5))
    P=[QP(list(row)) for row in zip(*coeff)]
    for z in [1,-1]:
        C=3242591731706757120 if i==1 else (-56998682783907840 if z==1 else 18999560927969280)
        d=-2 if i==1 else (-6 if z==1 else 2)
        assert all(gt(Q(x,C),z*Q(y,C)) for x,y in coeff)
        assert gt(q[0],z*q[1]) and gt(Q(97,100)-q[0],-z*q[1])
        # For J+ compare with q, for the other three use 1/1000.
        large=i==3 and z==1
        shiftP=[p(X+1) for p in P]
        L=shiftP if large else [1000*t for t in mul(q,shiftP)]
        f,g=[(p*b-l*a)/C for p,l in zip(P,L)]
        assert f.degree()==32+int(not large)
        assert all(gt(f[k],z*g[k]) for k in range(f.degree()+1))
        if large:
            S=[Q(0),Q(0)];T=[Q(1),Q(0)]
            for j in range(51):
                x=mul(T,[p(j)/C for p in P])
                if j<50:S=[u+v for u,v in zip(S,x)]
                T=mul(q,[t*a(j)/b(j) for t in T])
            assert gt(S[0]-Q(96,1000),S[1])
            assert gt(Q(104,1000)-S[0]-100*x[0]/3,-S[1]-100*x[1]/3)
        else:
            x,y=coeff[0]
            assert gt(Q(x,C)-Q(1,10),Q(z*y,C))
            assert gt(Q(102,1000)-Q(x,C),-Q(z*y,C))
            assert Q(102,1000)*Q(1000,999)<Q(104,1000)
        assert abs(d)-1<abs(d)*9*Q(96,1000) and abs(d)*Q(22,7)**2*Q(104,1000)<abs(d)+1
def export(i,P,D,N,H):
    def dump(f):return [str(v) for v in f.coeffs()]
    data={'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(p) for p in P],
          'T_denominator':dump(D),'R_numerator':[dump(n) for n in N],'R_denominator':dump(H)}
    Path(__file__).with_name(('G' if i==1 else 'J')+'_certificate.json').write_text(json.dumps(data,indent=2)+'\n')
def check(i,verbose=True):
    W,P,D,N,H=solve(i,verbose)
    from gjdata import G,J
    coeff=G if i==1 else J
    q=data(i)[2]
    ratio=Q(27,16*5**5*7**7) if i==1 else Q(7**7,16*3**9*5**5)
    assert q==[ratio*n for n in power([Q(1),Q(1)],8)]
    fac=Q(2,3*3242591731706757120) if i==1 else Q(-2,3*18999560927969280)
    assert W==[QP(list(z))*fac for z in zip(*coeff)]
    assert tuple(f.degree() for f in [*P,D,*N,H])==((46,46,44,21,21,19) if i==1 else (40,40,38,19,19,17))
    for den in (D,H):
        for f,k in den.factor()[1]:
            assert f.degree()==1
            x=-f[0]/f[1]
            assert x.denominator!=1 or x<0
    bounds(i,coeff)
    if '--export' in sys.argv:export(i,P,D,N,H)
    if verbose:print(('G+ and G- verified, degrees -2 and -2.' if i==1 else 'J+ and J- verified, degrees -6 and 2.'))
    return P,D,N,H
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    for i in [1,3]:check(i)
