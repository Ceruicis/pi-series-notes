"""Solve once to obtain the O polynomial certificate."""
import ohorn as o
from math import lcm,gcd,prod
from fractions import Fraction as R
import json
from pathlib import Path
def lead(T,tables):
    a=0
    for i in range(0,6,2):
        w=T[i];k=(0,i,1-sum(w),0)
        if k in tables:
            a+=tables[k]*(-8)**(i//2)*prod(R(x)**t for (x,y,s,b),t in zip(o.gam,w)if t)
    return a
def solve(T=None,d=1,kill=((0,2,0,0),)):
    if T is None:T=o.defT([0]*10+[3])
    tc,rows,g=o.layout(T,d)
    tc=[t for t in tc if t not in kill]
    key={r:i for i,r in enumerate(rows)}
    M=o.flint.fmpz_mat(len(rows),len(tc))
    for j,h in enumerate(o.eq(T,d,tc)):
        q=lcm(*(c.denominator for c in h.values()))
        for k,c in h.items():
            if c:M[key[k],j]=(q//c.denominator)*c.numerator
        # Use row operations on a column-scaled integer matrix.
        if not j:scale=[]
        scale.append(q)
    U,s=M.nullspace()
    print('nullity',s,flush=True)
    assert s==1
    v=[int(U[j,0])*q for j,q in enumerate(scale)]
    r=gcd(*v)
    C={a:b//r for a,b in zip(tc,v)if b}
    L=lead(T,C)
    assert L
    if L<0:C={k:-b for k,b in C.items()};L=-L
    print('leading coefficient',int(L) if L.denominator==1 else L,'nonzero',len(C),'max',max(map(abs,C.values())))
    return C,L
def write(C,L,fn):
    data={'T':[],'Q':[],'singular_coefficient':str(L),'order':'cosets (0,0), (0,1), (1,0), (1,1), (2,0), (2,1). Each list is [x exponent, y exponent, coefficient].'}
    for i,n in enumerate(('T','Q')):
        for j in range(6):data[n].append([[a,b,w] for (r,k,a,b),w in C.items()if (r,k)==(i,j)])
    Path(fn).write_text(json.dumps(data,indent=None),encoding='utf8')
if __name__=='__main__':
    C,L=solve()
    write(C,L,Path(__file__).with_name('O_horizontal.json'))
