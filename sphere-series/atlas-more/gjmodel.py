"""The two split quadratic configurations for G and J. All arithmetic is exact."""
from flint import fmpq as Q,fmpq_poly as QP,fmpq_mpoly_ctx as Ctx
from functools import lru_cache
from time import perf_counter
from math import prod
import sys
ctx=Ctx.get(('b','l','h','r','e'))
b,l,h,r,E=ctx.gens()
rel=E**2-2
v=l-b
m2=-(v+2)/2
D=r+b*l
w=1+E
c=(3+2*E)/8
cinv=8*(3-2*E)
def rd(f):return f%rel
def model(i):
    assert i in (1,3)
    e=(3-i)//2
    j=b**e
    F0,F1=(2*b+v,-(w*v+2)) if not e else (2+b*v,b*(w*v+2))
    L=1+b*l+c*v*(v+2)**2*j*j
    assert not rd(F0**2-m2*F1**2-4*L)
    G=h+c*v*(v+2)*j
    H=h-c*v*(v+2)*j
    W=l*(1-r)+h*h*cinv
    A=b*(1-v*l)-l*r
    assert not rd(W-A-G*H*cinv-v*L)
    J=b*(1-l*(1+v))+l*r*(b-1)
    assert not ((v+2)*b*D*(1-r)*l*A-(1+b*l)*(b**3*l*(1-r)**2+r*A*A)+D*J**2)
    Z=rd(2*(b*D*(1-r)*l*h-h*h*j*r*(W+A)-c*j*(b**3*l*(1-r)**2+r*A*A)))
    M=Z*v*h/4
    Y=rd(Z*H*h*cinv+2*b*(1-r)*A*D*l*h+2*c*v*j*D*J**2)
    Q1=rd(2*c*v*j*J*D*l*h)
    den=D*l*l*h*h
    numer=rd(2*(b*D*(1-r)*W*l-h*j*(b**3*l*(1-r)**2+r*W**2)))
    assert not rd((4*L*M+G*Y)*den+m2*Q1**2-numer*D*l*l*h**4)
    return (F0*den,F1*den,rd(F0*M),rd(-F1*M),rd(G*den),Y,Q1)
def vec(f,odd):
    a=[f]+[f.derivative(i)*x for i,x in enumerate((b,l,h,r))]
    if odd:
        a=[2*m2*q for q in a]
        a[1]+=f*b/2
        a[2]-=f*l/2
    return a
def determinant(rows):
    # Subsets of columns of successive exterior products.
    V={0:ctx.constant(1)}
    for row in rows:
        W={}
        for mask,q in V.items():
            for i,a in enumerate(row):
                if mask>>i&1 or not a:continue
                m=mask|1<<i
                acc=W.get(m,0)
                W[m]=acc-a*q if (mask>>(i+1)).bit_count()%2 else acc+a*q
        V={m:rd(f) for m,f in W.items()}
    return V[31]
def jac(i,verbose=True):
    tic=perf_counter()
    a,b1,d,f,g,y,q=model(i)
    if verbose:print('model',i,list(map(len,[a,b1,d,f,g,y,q])),round(perf_counter()-tic,2),flush=True)
    W=[vec(g,0),vec(y,0),vec(q,1)]
    j1=determinant([vec(a,0),vec(f,1)]+W)
    j2=determinant([vec(b1,1),vec(d,0)]+W)
    J=(j1+j2)/(4*m2)
    if verbose:print('jac sizes',len(j1),len(j2),len(J),J.degrees(),round(perf_counter()-tic,2),flush=True)
    a=0
    while not J%D:
        J=J//D;a+=1
    if verbose:print('reduction',a,len(J),J.degrees(),round(perf_counter()-tic,2),flush=True)
    return J,a
if __name__=='__main__':
    for i in map(int,sys.argv[1:]):jac(i)
