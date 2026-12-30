"""Exact algebra behind the iterated residue for M+ and M-.
The two arrays in M_aux.json are candidate polynomials. Every required
identity is checked by polynomial division over the rationals.
"""
from pathlib import Path
from functools import lru_cache
from itertools import combinations
import json
import sympy as sy
import flint as fl

path=Path(__file__).resolve().parent
Q=fl.fmpq_mpoly_ctx.get(('a','b','p','v'))
a,b,p,v=Q.gens()
A,B,P,V=sy.symbols('a b p v')
def qf(y):
    return Q.from_dict({k:fl.fmpq(int(t.p),int(t.q))for k,t in sy.Poly(sy.expand(y),A,B,P,V,domain=sy.QQ).terms()})
def div(x,y):
    z,r=divmod(x,y)
    assert not r
    return z
E=(p+2)*(5*p+4)**2*(p**2-20*p-8)*(4*p**2+19*p+4)
J=a*b+2*a+2
W=p**4*(p+8)**3
M=64*(1-p)**3
G=W*(b*b+2*b)+M*a**3
F=W*(2*p*p*a*b**3+(a*a+4*p*p*(a+1))*b*b)+M*a**5*(a+1)
R=G-W*v*J
L=2*p*p*b*b+a*a*((a+1)*v-b)
U=6*p*(p+8)**2
D=(1-p)*v*L
T=p**4*(1-p)**3*(p+8)**3
BB=U*W*T*a**3

def curve():
    # C is a quadratic in b, constructed by restricting to the elliptic curve G=0.
    lam=64*(1-P)**3/(P**4*(P+8)**3)
    H=A*A+3*P*(P+2)*A/(2*(1-P))+P*(P+2)*(P+8)/(3*(1-P))
    h=1+(2*P-1)*A/(2*P)+2*(1-P)**2*A**2/(3*P**2*(P+8))
    k=(4-P)/12+A/2
    g=lam*A**3
    t=h*h-g*k*k
    u=2*k*(h-k)
    c=-4*(P+8)/(1-P)
    f=36*P**4*(P-1)**2*(P+8)**3
    A2=H*H
    A1=2*A2+c*(A*A*u-2*P*P*(t-2*u))
    A0=A2*g+c*(A*A*t+2*P*P*g*u)
    C=qf(sy.cancel(f*A2))*b*b+qf(sy.cancel(f*A1))*b+qf(sy.cancel(f*A0))
    assert C.gcd(C.derivative(1))==1
    assert C.gcd(E*J*G)==1
    # No two-dimensional part is supported over J=G=0.
    assert atj(C)[0].gcd(atj(G)[0])==1
    return C

def atj(X,n=0):
    # Return a^n X(a,-2(a+1)/a,p,v), increasing n as necessary.
    n=max(n,int(X.degrees()[1]))
    return sum((y*a**(n-j+i)*(-2*a-2)**j*p**k*v**l for (i,j,k,l),y in X.terms()),p*0),n

def om1():
    C=curve()
    js=json.loads((path/'M_aux.json').read_text(encoding='utf8'))
    Y=Q.from_dict({(i,j,k,0):c for i,j,k,c in js['Y']})
    assert not (Y**2-(U*E)**2*(1-p)*G*F)%C
    assert a*a*(a+1)*G+W*b*(2*p*p*b-a*a)*J==F
    assert F-W*J*L==a*a*(a+1)*R
    e=(P+2)*(5*P+4)**2*(P**2-20*P-8)*(4*P**2+19*P+4)
    inv=qf(sy.invert(20736*(P-1)**4,e,P))
    C0=(inv*C)%E
    O=[]
    for j in range(3):
        t=Y*C.derivative(j)
        f,r=divmod(t%E,C0)
        assert not r%E
        phi=(f*inv)%E
        X=div(t-C*phi,E)
        psi=Q.from_dict({(i,0,k,0):fl.fmpq(c) for i,k,c in js['Psi'][j]})
        x=T*X-C*psi
        xx,n=atj(x,5)
        assert n==5
        q=div(xx,atj(G)[0])
        O.append(div(a**3*x-q*R,J))
        assert not (O[-1]*J*E-a**3*T*Y*C.derivative(j)+q*E*R)%C
    return C,O+[0*a]

E3=tuple(combinations(range(4),3))
def d(X):return [X.derivative(j)for j in range(4)]
def wedge(x,y,i,j):return x[i]*y[j]-x[j]*y[i]
def sizes(y):return (len(y),y.degrees())
def triple(N,info=False):
    C,O=N
    bc=BB*C
    A=d(R);B0=d(bc);H=d(D)
    s2={}
    c2=[2*D*f+bc*g for f,g in zip(B0,H)]
    for i,j in combinations(range(4),2):
        x=2*D*bc*(O[j].derivative(i)-O[i].derivative(j))-wedge(c2,O,i,j)
        s2[i,j]=x
    L=[]
    for i,j,k in E3:
        x=A[i]*s2[j,k]-A[j]*s2[i,k]+A[k]*s2[i,j]
        L.append(x)
        if info:print('triple',i,j,k,sizes(x),flush=True)
    return L
def evalhom(P,s,t,k):
    cols=[{}for _ in range(k+1)]
    for (i,j,q,r),c in P.terms():cols[r][i,j,q,0]=c
    return sum(Q.from_dict(cc)*s**r*t**(k-r)for r,cc in enumerate(cols)if cc)
def negJ(P,n):
    D={}
    for (i,j,k,h),c in P.terms():
        if i>=n:D[i-n,j,k,h]=c
    u=Q.from_dict(D)
    assert not P.degrees()[1]>0
    for i in range(n):
        v0={(0,0,j,r):c for (x,_,j,r),c in P.terms()if x==i}
        if v0:u+=Q.from_dict(v0)*(-(b+2)/2)**(n-i)
    return u
def restore(T0,k):
    g0,_=atj(G)
    s=T0;f=0
    for m in range(k,0,-1):
        u,n=atj(s,2*m)
        q=div(u,g0**m)
        y=negJ(q,n-2*m)
        f+=y*(W*v)**m
        s=div(s-y*G**m,J)
    return f+s
def red(P,k,C,verify=True):
    t0=div(evalhom(P,G,W*J,k),C*C)
    u=restore(t0,k)
    if verify:assert evalhom(u,G,W*J,k)==W**k*t0
    return u
def lift3(N,info=True):
    L=triple(N,info)
    k=max(int(x.degrees()[3])for x in L)
    Z=[]
    for r in L:
        z=red(r,k,N[0])
        Z.append(z)
        if info:print('red',sizes(z),flush=True)
    div0=W**k*BB**2
    common=div0
    for x in Z:common=common.gcd(x)
    if info:print('common',sizes(common),sizes(div(div0,common)),flush=True)
    return [div(z,common)for z in Z],div(div0,common)
