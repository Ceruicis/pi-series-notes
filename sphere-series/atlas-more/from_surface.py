"""Derive the summation weights without putting them into the linear systems."""
from flint import fmpq as Q, fmpq_poly as Poly, fmpq_mat
from math import gcd,lcm,prod
from time import perf_counter
import sys
def cycl(*ds):
    return sorted(Q(i,d) for d in ds for i in range(1,d) if gcd(i,d)==1)
def data(name):
    if name=='K-':
        import kproof as pf
        return pf,cycl(12,14,16),cycl(2,3,7,8),[2**18*27*v for v in pf.power([Q(-1),Q(1)],20)]
    if name=='T24a':
        import t24proof as pf
        q=[Q(16,5**10),Q(0)]
        for i in range(16):q=pf.mul(q,[Q(-1),Q(1)])
        return pf,cycl(4,8,12,14,16),cycl(2,3,5,5,6,7),q
    raise ValueError(name)
def polynomial(L):
    return prod((Poly([a,1]) for a in L),start=Poly([1]))
def solve(name):
    tic=perf_counter()
    pf,up,down,q=data(name)
    F,D=pf.rational(pf.moments())
    X=Poly([0,1]);Xp=X+1
    A=polynomial(up);V=polynomial(down)
    B=Xp**5*V
    d=max(e.degree() for e in F)
    r=A.degree()
    Y=B*D(Xp)
    Z=D*D(Xp)*Xp**5
    J=pf.mul(q,[A*D,Poly([])])
    # Each entry below is a column polynomial in Q(sqrt(2))[n].
    C=[[Z*X**j,Poly([])] for j in range(r)]
    C+=[[J[0]*Xp**i-Y*X**i,J[1]*Xp**i] for i in range(1,d+1)]
    L=[v*Y for v in F]
    count=len(C)
    C+=[[b*2,a] for a,b in C]
    C.append(L)
    height=1+max(v.degree() for blocks in C for v in blocks)
    M=fmpq_mat([[col[i][j] for col in C] for i in range(2) for j in range(height)])
    print('system',name,M.nrows(),M.ncols()-1,round(perf_counter()-tic,2),flush=True)
    M,rank=M.rref()
    assert rank==2*count and M[rank-1,rank-1]==1
    Y=[M[i,rank] for i in range(rank)]
    W=[Poly(Y[i:i+r]) for i in [0,count]]
    N=[Poly([0]+Y[i+r:i+count]) for i in [0,count]]
    for f,g,l,m in zip(F,W,N,pf.mul(q,[v(Xp)*A for v in N])):
        assert not ((f+l)*B*D(Xp)-g*Z-m*D)
    # Only after solving the system do we compare the recovered weight.
    if name=='K-':raw=[z/V(0) for z in W]
    else:raw=[W[1]/V(0),W[0]/(2*V(0))]
    rr=lcm(*(int(v.denominator) for a in raw for v in a.coeffs()))
    dd=gcd(*(int(v*rr) for a in raw for v in a.coeffs()))
    c=Q(-dd if raw[0][1]<0 else dd,rr)
    L=[v/c for v in raw]
    print('rank',rank,'poly degrees',[h.degree() for h in L],'content',c,'elapsed',round(perf_counter()-tic,2),flush=True)
    assert max(v.degree() for v in L)==r-3
    P=[tuple(int(x[j]) for x in L) for j in range(r-2)]
    return W,N,c,P
def check(name):
    W,N,c,P=solve(name)
    pf,A,U,q=data(name)
    ref=pf.coefficients
    g=gcd(*(v for pair in ref for v in pair))
    assert [(g*a,g*b) for a,b in P]==ref
    C=pf.problem()[-1]
    assert c*C/g==Q(-8 if name=='K-' else 16,3)
    print('Matched every coefficient. Table multiplier',g)
    return P
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    for name in sys.argv[1:] or ['K-','T24a']:check(name)
