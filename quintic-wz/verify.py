"""Exact checks of (3), the four principal parts and all 36 weights.
Optional argument: directory containing the two Pi Atlas data files.
Python 3.10 or later, standard library only.
"""
from pathlib import Path
from fractions import Fraction as Q
from math import prod, gcd
from collections import Counter
import json
import sys

if not __debug__:
    raise RuntimeError("Run the checks without -O.")

here=Path(__file__).resolve().parent
# Coefficients of 5^8 W in x^i y^(2j), ordered by increasing i, then j.
# P, T and S below are the scaled polynomials 5^8 W, 125 Q and 5^4 S.
table=[
    (1152, 70272), (584000, -1305120),
    (-1065000, 3030000), (0, -1650000),
    (625000, 0), (413280, 2471520),
    (14013000, -24431800), (-28052500, 40227500),
    (13437500, -15512500), (1250000, 0),
    (11272000, 37219680), (109605000, -199277000),
    (-172656250, 208368750), (53906250, -44968750),
    (115443000, 297710200), (417620000, -895400000),
    (-452031250, 524993750), (52656250, -40468750),
    (617580000, 1406183000), (872187500, -2367612500),
    (-548281250, 648843750), (1945572500, 4132672500),
    (1010000000, -3668600000), (-254218750, 317656250),
    (3755468750, 7657493750), (597343750, -3081781250),
    (4378593750, 8711518750), (135468750, -1083906250),
    (2836406250, 5561906250), (784843750, 1526718750),
]
exps=[(i,j) for i in range(10) for j in range(0,10-i,2)]
assert len(table)==len(exps)==30
def add(u,v):
    return u[0]+v[0],u[1]+v[1]
def k(u,t):
    return u[0]*t,u[1]*t
def mul(u,v):
    return u[0]*v[0]+5*u[1]*v[1],u[0]*v[1]+u[1]*v[0]
def pw(u,n):
    v=(1,0)
    for _ in range(n):v=mul(v,u)
    return v
def P(x,y,sg=1,hom=False):
    a=b=0
    for (u,v),(i,j) in zip(table,exps):
        if hom and i+j!=9:continue
        h=x**i*y**j
        a+=u*h;b+=v*h
    return a,b*sg
def T(x,y,sg=1):
    return k((100*x*x+100*y*(y+1)+20,sg*(200*x*x-60*x+4)),-(2*y+1))
def S(t):return prod(5*t+j for j in range(1,5))
def D(x,y):return (2*x+1)*prod((2*x+j+1)*(3*x+j+1)*(3*x+j+2) for j in (y,-y))
def check_polys():
    # Polynomial in x,y of total degree <=15. Vanishing on the triangular
    # lattice checks every coefficient over Q[s]/(s^2-5).
    for x in range(16):
        for y in range(16-x):
            a=(2*x+1-y)*(3*x+2-y)
            b=(2*x+2+y)*(3*x+3+y)
            w=add(k(P(x,y+1),a*S(x+y)),k(P(x,y),-b*S(y-x)))
            z=mul((625,-275),k(T(x+1,y),S(x)*S(x+y)*S(y-x)))
            z=add(z,k(T(x,y),-2*5**12*D(x,y)*b*2*x*(2*x-y)*(3*x-y)))
            assert k(w,2*5**3)==z
    for i in range(1,5):
        y=Q(i,5)
        assert k(P(0,y),1/(5**8*y**2*(1-y**2)**2*(4-y**2)))==(Q(2,5),Q(2,5)*(1 if i in (1,4) else -1))
    print('136 triangular evaluations over Z[sqrt(5)], and all 4 principal parts verified')
def read_params(a,b,sg):
    assert a>=1 and 0<=b and gcd(a,b)==1 and (a*a+b*b)**2<20*a**4
    m=(5*a,5*(a+b),5*(a-b),-a,-a-b,-a+b,-2*a,-2*a-b,-2*a+b,-3*a-b,-3*a+b)
    d=Counter()
    for t in m:
        if t:d[abs(t)]+=1 if t>0 else -1
    m=sorted((+d).elements())+sorted(-x for x in (-d).elements())
    assert gcd(*m)==1 and sum(m)==0
    p=Counter()
    for t in m:
        for j in range(1,abs(t)+1):
            p[Q(j,abs(t))]+=1 if t>0 else -1
    assert p.pop(Q(1))==-5
    A=sorted((+p).elements());U=sorted((-p).elements())
    c=Q(625,2),Q(-275*sg,2)
    J=k(pw(c,a),Q(1,5**(15*a)))
    q=k(J,prod(Q(abs(t))**t for t in m))
    assert q[0]>0 and q[0]**2>5*q[1]**2 and q[1]
    x=1-q[0];y=-q[1]
    if y>=0:assert x>=0 or 5*y*y>x*x
    else:assert x>0 and x*x>5*y*y
    return m,A,U,q,J,c
def weight(n,a,b,sg,c,U):
    x=a*n;y=b*n
    R=(1,0);w=(0,0)
    for _ in range(a):
        w=add(w,k(mul(P(x,y,sg),R),Q(1,5**8*D(x,y))))
        z=(2*x+2)*(2*x+2+y)*(2*x+2-y)*(3*x+3+y)*(3*x+3-y)
        R=k(mul(R,c),Q(S(x)*S(x+y)*S(x-y),5**12*D(x,y)*z))
        x+=1
    for _ in range(b):
        z=(2*x-y)*(3*x-y)
        w=add(w,k(mul(T(x,y,sg),R),Q(10*x*z,S(y-x))))
        R=k(R,Q(S(x+y)*z,S(y-x)*(2*x+1+y)*(3*x+1+y)))
        y+=1
    return k(w,sg*prod(1+n/t for t in U))
def check_row(row):
    a,b,s=row['a'],row['b'],row['sign']
    M,A,U,q,J,c=read_params(a,b,s)
    assert M==row['M'] and A==list(map(Q,row['A'])) and U==list(map(Q,row['U']))
    assert q==tuple(map(Q,row['q'])) and J==tuple(map(Q,row['J']))
    assert len(A)==row['order']==len(U)+5 and len(row['P'])==len(A)-2
    C=Q(row['C'])
    assert C*C==Q(row['C2'][0]) and not Q(row['C2'][1])
    # Once the pole bound of the theorem is proved, r-2 points determine P.
    for n in range(len(A)-2):
        val=(0,0)
        for t in reversed(row['P']):val=add(k(val,n),tuple(map(int,t)))
        assert k(weight(n,a,b,s,c,U),C)==val,(row['id'],n)
    return len(A)-2

# Multipliers convert the primitive pairs in examples.json to the
# original atlas normalization. A pair (u,v) denotes u+v sqrt(5).
aliases={
    'V1_0+':('I-',(0,25)), 'V1_0-':('I+',(0,25)),
    'V1_1+':('H-',(50,0)),
    'V2_1+':('F-',(0,Q(1,5))), 'V2_1-':('F+',(0,Q(1,5))),
    'V2_3+':('L-',(625,0)),
    'V3_1+':('P-',(1,0)), 'V3_1-':('P+',(-1,0)),
}

def check_atlas(rows,directory):
    def load(name):
        data=(directory/name).read_text('utf8').split('=',1)[1].strip()
        return {w['id']:w for w in json.loads(data.removesuffix(';'))}
    main=load('pi2-data.js')
    extra=load('pi2-quintic.js')
    assert not (main.keys() & extra.keys())
    assert {w['id'] for w in rows if w['id'] not in aliases}==extra.keys()
    for w in rows:
        key,scale=aliases.get(w['id'],(w['id'],(1,0)))
        ent=(main if w['id'] in aliases else extra)[key]
        assert ent['proved'] and ent['radicand']==5
        assert ent['direction']==[w['a'],w['b'],w['sign']]
        assert sorted(map(Q,ent['A'].split(',')))==list(map(Q,w['A']))
        assert sorted(map(Q,ent['B'].split(',')))==[1+Q(t) for t in w['U']]
        assert list(map(Q,ent['qParts']))==list(map(Q,w['q']))
        p=list(zip(map(Q,ent['P'].split(',')),map(Q,ent['P1'].split(',')),strict=True))
        assert p==[mul(tuple(map(Q,t)),scale) for t in w['P']],key
        c,d=ent['constant']
        assert d in (1,5)
        assert k(scale,Q(w['C']))==((Q(c),0) if d==1 else (0,Q(c))),key
    print('Exact atlas match: 8 original normalizations and 28 separate examples.')

if __name__=='__main__':
    check_polys()
    rows=json.loads((here/'examples.json').read_text('utf8'))
    assert len(rows)==36 and len(set(r['id'] for r in rows))==36
    for r in rows:
        assert r['sign'] in (1,-1) and r['a']<=6
        assert r['id']=='V%d_%d%s'%(r['a'],r['b'],'+' if r['sign']==1 else '-')
        assert gcd(*(int(x) for p in r['P'] for x in p))==1 and Q(r['C'])>0
    print('Exact interpolation:',len(rows),'formulas,',sum(check_row(r) for r in rows),'coefficient pairs')
    if len(sys.argv)>1:
        check_atlas(rows,Path(sys.argv[1]))
