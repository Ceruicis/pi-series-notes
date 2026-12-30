"""One more exterior derivative, and two exact divisions by the normal equation."""
import mgeometry as mf
from mgeometry import div
import flint as fl
from itertools import combinations
import time,json
Q=fl.fmpq_mpoly_ctx.get(('a','b','p','v','z','u'))
a,b,p,v,z,u=Q.gens()
def up(x):return x.project_to_context(Q)
def sizes(X):return len(X),tuple(map(int,X.degrees()))
def alpha(X):return X%(u*u-2)
H=z*(1-p)-p-8
J=a*b+2*a+2
M=v*J-b*b-2*b
R=p**4*z**3*M-64*a**3
R0=up(mf.R)
D0=v*(2*p*p*b*b+a*a*((a+1)*v-b))
S=17-12*u
Y2=(z-S*p)*D0
L0=192*a**3*p
norm0=27*13824*9**17*192
def lift(X,info=False):
    n=max(3,int(X.degrees()[4]))
    ys=[{}for i in range(n+1)]
    for (i,j,k,l,m,o),d in X.terms():
        ys[m][i,j,k,l,0,o]=d
    num=sum(Q.from_dict(T)*(p+8)**i*(1-p)**(n-i)for i,T in enumerate(ys)if T)
    Z=div(-num,R0)
    out=div(X-Z*((z+1)/9)**(n-3)*R,H)
    if info:print('quotient',n,sizes(Z),sizes(out),flush=True)
    return out
def q4(data,info=True):
    den,*vec=data
    assert up(den)==36*a**6*p**12*(p-1)**3*(p+8)**12
    psi=(z-8+6*u)*(z+1)
    nu=z*(3*(z+1)+17*(z-8+6*u))-11*psi
    # contribution for each omitted differential i
    out=0*a
    for i in range(4):
        V=up(vec[3-i])*(-1)**i
        rat=64*(3*a*a*p*(i==0)-4*a**3*(i==2))-p**5*z**3*M.derivative(i)
        def delta(B):return L0*B.derivative(i)+rat*z*B.derivative(4)
        w=192*(9*a*a*p*(i==0)+12*a**3*(i==2))
        out+= V*(Y2*(nu*H*rat-psi*delta(H)-psi*H*w)-fl.fmpq(3,2)*psi*H*delta(Y2))
        out+=Y2*H*psi*(L0*V.derivative(i))
    out=alpha(out)
    if info:print('initial',sizes(out),flush=True)
    z2=lift(lift(out,info),info)
    if info:print('final',sizes(z2),flush=True)
    return z2

from math import prod
from functools import lru_cache
import math
from flint import fmpz_poly as Z
cs=(6,7,3,2,4,4,8,1,6,7,5,8,9)
def idx(i,j,k,l,m):
    i-=11;j-=4;k-=7;l+=1;m-=21
    d=(2*m*2+3*k)%6
    A=(k+d)//2;B=(m-d)//3
    e=A-2*B-10
    h=A-j-l-3,-B-2,i-j-2*l+2*A+B-3,j+l-7-2*B,i+2*A-B-13,l-i-A-2*B-2
    u=d+2,e+2,*h,d,e,h[0]+h[1],h[2]+h[3],h[4]+h[5]
    return u,d,(-1 if (A+B)%2 else 1),j+l-2*A+8*B-sum(u[:8])
def spow(d):
    a=1;b=0
    for j in range(d):a,b=17*a-24*b,17*b-12*a
    return a,b
def gather(F):
    assert len(F)==768371
    idxs=[]
    terms=[];c=0;den=1;L=0
    sp=[spow(d)for d in range(6)]
    for mn,g in F.terms():
        key=mn[:5];t=int(mn[-1])
        if not c or key!=prev:
            prev=key
            u,d,s,log=idx(*map(int,key))
            a,b=sp[d];a*=s;b*=s
            idxs.append(u);c+=1
            terms.append([log,0,0,1])
            L=min(L,log)
        n=terms[-1];r=int(g.p);q=int(g.q)
        n0=n[3];den=math.lcm(den,q)
        aa,bb=(a,b)if not t else(2*b,a)
        n[1]=n[1]*q+r*aa*n0;n[2]=n[2]*q+r*bb*n0;n[3]=n0*q
    for it,row in enumerate(terms):
        e,f,g,q=row
        assert (f*den)%q==0 and (g*den)%q==0
        terms[it]=((f*den//q)<<(e-L),(g*den//q)<<(e-L))
    w=terms
    c0=math.gcd(*(v[0]for v in w),*(v[1]for v in w))
    rat=fl.fmpq(-3*32**5*16*c0,9*norm0*den*2**(-L))
    assert len(idxs)==384268
    return idxs,[(a//c0,b//c0)for a,b in w],rat

def horner(data,diagnose=True):
    mat,w,rat=data
    ops=((2,3,10),(1,5,9),(4,7,11),(6,12),(0,8))
    low=[min(col) for col in zip(*mat)]
    high=[max(col) for col in zip(*mat)]
    base=[min(0,c)for c in low[:8]]+[max(0,c)for c in high[8:]]
    rg=[max(0,c)-min(0,d)for c,d in zip(high,low)]
    fs=[]
    for i,(s,c)in enumerate(zip(cs,base)):
        if i<8:
            fs.append([Z([2*(c+j)+1,2*s])for j in range(rg[i])])
        else:fs.append([Z([c-j,s])for j in range(rg[i])])
    D=prod((prod(z[:abs(d)]) for z,d in zip(fs,base)),start=Z([1]))
    @lru_cache(None)
    def factor(i,a,b):return prod(fs[i][a:b],start=Z([1]))
    indices=[]
    for g in ops:
        def key(x):return tuple(x[i]-base[i]if i<8 else base[i]-x[i]for i in g)
        keys=sorted(set(key(x)for x in mat))
        where={e:i for i,e in enumerate(keys)}
        indices.append((keys,[where[key(x)]for x in mat]))
    keys=sorted(range(len(w)),key=list(zip(*(u[1] for u in indices))).__getitem__)
    a2=[tuple(idx[1][j]for idx in indices)for j in keys]
    c=[w[i]for i in keys]
    rates=[0]*len(ops);t0=time.time()
    def rec(i,lo,hi):
        if i==len(ops):
            assert hi-lo==1
            return c[lo]
        ind=indices[i][0];group=ops[i];rows=[]
        while lo<hi:
            it=a2[lo][i];m=lo+1
            while m<hi and a2[m][i]==it:m+=1
            rows.append((ind[it],*rec(i+1,lo,m)))
            lo=m
        rates[i]+=len(rows)
        lows=tuple(map(min,zip(*(r[0]for r in rows))))
        u=Z([]);v=Z([])
        for r,f,g in rows:
            T=prod((factor(h,d,b)for h,d,b in zip(group,lows,r)if b>d),start=Z([1]))
            u+=T*f;v+=T*g
        common=prod((factor(h,0,d)for h,d in zip(group,lows)if d),start=Z([1]))
        return u*common,v*common
    U,V=rec(0,0,len(a2))
    if diagnose:print('sum',rates,'degrees',U.degree(),V.degree(),D.degree(),'seconds',time.time()-t0,flush=True)
    cc=D.gcd(U).gcd(V);U,V,D=U//cc,V//cc,D//cc
    if diagnose:print('reduced',U.degree(),V.degree(),D.degree(),flush=True)
    lc=D.leading_coefficient()
    return [fl.fmpq_poly(f)*rat/lc for f in (U,V)],fl.fmpq_poly(D)/lc

def transform(diagnose=True):
    vec,den=mf.lift3(mf.om1(),diagnose)
    out=q4([den,*vec],diagnose)
    arr=gather(alpha(out*(z+1)**16*(z-8+6*u)**2))
    return horner(arr,diagnose)
