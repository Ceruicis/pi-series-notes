"""Exact recurrences for the O- bivariate period.  We seek
    (V+p/2) T = (z(1-p)-p-8) Q,
where V=z(1-p) p d/dp+p(z+1) z d/dz. Each letter is a bilateral
gamma series; u=x+y, v=y, powers p^(-3x+i) z^(2y+j).
t[a] means shifting the argument of a numerator by t or a denominator
by -t. Cancellation is performed before specialization at lattice points."""
from itertools import product
from functools import lru_cache
from math import comb
from time import perf_counter
from collections import Counter,defaultdict
from fractions import Fraction as R
import flint
import sys
# x,y, numerator sign, base shift
H=R(1,2)
gam=((1,1,1,R(1,3)),(1,1,1,R(2,3)),(1,1,-1,1),
     (1,2,1,H),(2,1,1,H),(-1,2,1,H),(2,0,1,H),(3,0,-1,H),
     (1,2,-1,1),(1,3,-1,1),(0,1,-1,1))
# monomial weight of p^i z^j times 864^x(27/256)^y
G=tuple((-2*a*sg,3*b*sg)for a,b,sg,c in gam)
gp=tuple(max(a,0)+max(b,0)for a,b in G)
reps=tuple(product(range(3),range(2)))
corners=((0,0),(1,0),(0,1),(1,1))
h=(-8,-1,1,-1)
@lru_cache(None)
def mon(d):
    return tuple((i,k-i)for k in range(d+1)for i in range(k+1))
def defT(shift=None):
    if shift is None:shift=[0]*len(gam)
    return tuple(tuple((a*i+b*j+z)//6 for (a,b),z in zip(G,shift)) for i,j in reps)
def inc(t,lo=1):
    # lower bound on shifts for h times u to lie in t, or gcd for h*t.
    return tuple(tuple((a*i+b*j+z+lo*c)//6 for (a,b),z,c in zip(G,t,gp)) for i,j in reps)
def outshift(i,j,k):
    e,f=corners[k]
    m,r=divmod(i+e,3);n,s=divmod(j+f,2)
    return 2*r+s,m,n
def diff(m,n):
    return tuple((a*m-b*n)*sg for a,b,sg,c in gam)
def io(T):
    ds=defaultdict(list);U=defaultdict(list)
    for t,(i,j)in enumerate(reps):
        for k in range(4):
            o,m,n=outshift(i,j,k)
            d=diff(m,n)
            ds[o].append(tuple(a+b for a,b in zip(T[t],d)))
            U[t].append(tuple(a-b for a,b in zip(T[o],d)))
    A=tuple(tuple(map(min,zip(*ds[t])))for t in range(6))
    B=tuple(tuple(map(max,zip(*U[t])))for t in range(6))
    return A,B
def denom(q):
    return list(map(sum,q))
def layout(T,d=1):
    A,B=io(T)
    tables=tuple((k,it,a,b)for k in range(2)for it,t in enumerate(T)for a,b in mon(d+k-sum(t)))
    rows=tuple((it,a,b)for it,t in enumerate(A)for a,b in mon(d+1-sum(t)))
    gauge=tuple((it,a,b)for it,t in enumerate(B)for a,b in mon(d-sum(t)))
    return tables,rows,gauge
def telmul(C,a,b,c):
    D=defaultdict(int)
    for (i,j),w in C.items():
        if a:D[i+1,j]+=w*a
        if b:D[i,j+1]+=w*b
        if c:D[i,j]+=w*c
    return D
@lru_cache(maxsize=10000)
def poch(t,tt,m,n):
    D={(0,0):864**m*R(256,27)**n}
    for l,((a,b,s,c),w,v,e)in enumerate(zip(gam,t,tt,diff(m,n))):
        assert w+e>=v
        for i in range(v,w+e):
            D=telmul(D,a,b,c+(i if s==1 else -i-1))
    return D
def shiftmul(E,f,a,b,m,n,d):
    C=f
    for _ in range(a):C=telmul(C,1,0,m)
    for _ in range(b):C=telmul(C,0,1,-n)
    for (i,j),c in C.items():
        if c:E[d,i,j]+=c
def eq(T,d,tables=None):
    A,B=io(T)
    if tables is None:tables=layout(T,d)[0]
    F={}
    for it,(i,j) in enumerate(reps):
        for k in range(4):
            o,m,n=outshift(i,j,k)
            E=poch(T[it],A[o],m,n)
            F[1,it,k]={v:-h[k]*w for v,w in E.items()}
            if k:
                a,b,c=[None,(0,2,j+H),(-3,0,i),(3,2,j-i)][k]
                F[0,it,k]=telmul(E,a,b,c+a*m-b*n)
    for q,it,a,b in tables:
        M=defaultdict(int)
        for k in range(1-q,4):
            o,m,n=outshift(*reps[it],k)
            shiftmul(M,F[q,it,k],a,b,m,n,o)
        yield M
def mod(x,p):
    return int(x.numerator)*pow(int(x.denominator),-1,p)%p
def test(T,d,p=1000003,show=True,get=False):
    t0=perf_counter();tc,rows,gau=layout(T,d);idx={z:i for i,z in enumerate(rows)}
    M=flint.nmod_mat(len(rows),len(tc),p)
    for j,C in enumerate(eq(T,d,tc)):
        for k,x in C.items():
            if x:M[idx[k],j]=mod(x,p)
    r=M.rank();nr=len(tc)-r-len(gau)
    if show:print('shape',denom(T),d,len(tc),len(rows),len(gau),'extra',nr,round(perf_counter()-t0,2),flush=True)
    if get:return M,tc,rows,gau
    return nr
def scan():
    for w in range(0,6):
        T=defT([w]*len(gam))
        print('shift',w,'sums',*(denom(r)for r in [T,*io(T)]))
        for d in (0,1,2,3):
            if len(layout(T,d)[0])<1800:test(T,d)
if __name__=='__main__':scan()
