"""The E pair. The square root d is a coordinate on an unramified torus cover."""
from flint import fmpq_mpoly_ctx as Ctx, fmpq as Q, fmpq_poly as QP
from time import perf_counter
from math import prod,gcd,comb
from collections import Counter,defaultdict
import sys
ctx=Ctx.get(('g','H','d','t','r'))
g,H,d,t,r=ctx.gens()
rel=r*r-2
def rd(f):return f%rel
w=1+r
c=rd(w**4/16)
s=t*(1-t)
R=t+(1-t)*g
k=-4*c-d**2*(g-2)*H         # d^2 times k
W=d**2*(1-t)**2*H+s*k        # d^2 times W
def model():
    F0=g*(g-1)*d*d+w**2/2
    F1=d*(g*w-r)
    F=rd(F0+F1);Fb=rd(F0-F1)
    G=H-1-g**3*d*d
    assert not rd(F*Fb+k-g**2*d**4+d**2*(g-2)*G)
    L=t*t+s*g*H
    M=rd(4*W*Fb*L)
    Y=rd(4*W*(d*d*((1-t)*R*H+(g-2)*L)+s*k*g))
    Q0=rd(d**3*(2*g*g*W-t*t*d*d))
    D0=rd(d**10*t**4-4*d**4*R*W*((1-t)*d*d*H*(1-H)+t*k))
    assert not rd(d**4*(F*M+G*Y)+Q0*Q0-D0)
    return d**4*F,M,d**4*G,Y,Q0
def determinant(rows):
    V={0:ctx.constant(1)}
    for row in rows:
        W0={}
        for mask,q in V.items():
            for i,a in enumerate(row):
                if mask>>i&1 or not a:continue
                m=mask|1<<i
                acc=W0.get(m,0)
                W0[m]=acc-a*q if (mask>>(i+1)).bit_count()%2 else acc+a*q
        V={m:rd(f) for m,f in W0.items()}
    return V[31]
def jac(verbose=True):
    tic=perf_counter()
    f=model()
    if verbose:print('model',list(map(len,f)))
    J=determinant([[p,p.derivative(0),H*p.derivative(1),d*p.derivative(2),p.derivative(3)] for p in f])
    if verbose:print('jac',len(J),J.degrees(),round(perf_counter()-tic,2))
    i=0
    while not J%W:
        J=J//W;i+=1
    if verbose:print('reduction',i,len(J),J.degrees())
    return J,i
if __name__=='__main__':jac()
