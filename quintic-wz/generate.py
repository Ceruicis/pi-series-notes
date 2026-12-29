"""Table-free exact formulas in Q(sqrt(5)). Python 3.10+, standard library.
python generate.py 3 2 1 [out.json]   |   python generate.py
"""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from math import gcd,lcm,prod
from pathlib import Path
import json,sys

if not __debug__:
    raise RuntimeError("Run the checks without -O.")

# Pairs are u+v sqrt(5).
def add(p,q):return (p[0]+q[0],p[1]+q[1])
def scale(p,x):return (p[0]*x,p[1]*x)
def mul(p,q):return p[0]*q[0]+5*p[1]*q[1],p[0]*q[1]+p[1]*q[0]
def positive(q):
    x,y=q
    if y>=0:return x>0 or 5*y*y>x*x
    return x>0 and x*x>5*y*y
def S(x):return prod(x+Q(i,5) for i in range(1,5))
def D(x,y):return (2*x+1)*prod((2*x+t+1)*(3*x+t+1)*(3*x+t+2) for t in (y,-y))
def vertical(x,y,e):
    return scale((100*x*x+100*y*(y+1)+20,e*(200*x*x-60*x+4)),-(2*y+1)*Q(1,125))
@cache
def samples(x,e):
    # The factor -2x is cancelled before sampling, also valid at x=0.
    Y=[-x-Q(j,5) for j in range(1,5)]
    Z=[y*y for y in Y]
    c=[]
    for i,y in enumerate(Y):
        den=prod((y-x+Q(j+1,5))*(Z[i]-Z[j]) for j in range(4) if i!=j)
        c.append(scale(vertical(x,y,e),-(2*x-y)*(3*x-y)*D(x,y)/den))
    return Z,c
def horizontal(x,y,e):
    Z,c=samples(x,e)
    u=[y*y-z for z in Z]
    p=(Q(8,5)*(2*x+1)*prod(u),0)
    for i in range(4):p=add(p,scale(c[i],prod(u[:i]+u[i+1:])))
    return p
def parameters(a,b,e):
    if not (e in (1,-1) and a>0 and b>=0 and gcd(a,b)==1 and (a*a+b*b)**2<20*a**4):
        raise ValueError('need a>0, 0<=b/a<sqrt(2*sqrt(5)-1), gcd(a,b)=1 and sign +1 or -1')
    L=(2*a,2*a+b,2*a-b,3*a+b,3*a-b)
    d=Counter()
    for t in (a,a+b,a-b):
        if t:
            d[5*abs(t)]+=1 if t>0 else -1
            d[abs(t)]-=1 if t>0 else -1
    d.subtract(L)
    M=sorted((+d).elements())+sorted(-t for t in (-d).elements())
    h=Counter()
    for t in M:
        for i in range(1,abs(t)):h[Q(i,abs(t))]+=1 if t>0 else -1
    A=sorted((+h).elements());U=sorted((-h).elements())
    assert len(A)==len(U)+5 and gcd(*M)==1 and sum(M)==0
    c=(Q(625,2),-e*Q(275,2))
    J=(1,0)
    for _ in range(a):J=mul(J,scale(c,Q(1,5**15)))
    q=scale(J,prod(Q(abs(t))**t for t in M))
    if not positive((1-q[0],-q[1])):raise ValueError('q must be <1')
    return M,A,U,J,q,c
def sample(n,a,b,e,U,c):
    x=a*n;y=b*n
    step=(1,0);h=(0,0)
    for i in range(a):
        t=D(x,y)
        h=add(h,scale(mul(step,horizontal(x,y,e)),Q(1,t)))
        den=t*(2*x+2)*prod((2*x+2+j)*(3*x+3+j) for j in (y,-y))
        step=scale(mul(step,c),S(x)*S(x+y)*S(x-y)/den)
        x+=1
    for j in range(b):
        t=(2*x-y)*(3*x-y)/S(y-x)
        h=add(h,scale(mul(step,vertical(x,y,e)),2*x*t))
        step=scale(step,t*S(x+y)/((2*x+y+1)*(3*x+y+1)))
        y+=1
    return scale(h,e*prod((1+n/u for u in U),start=Q(1)))
def interp(vals):
    # Newton forward differences in the basis binomial(z,j).
    f=[(0,0)]*len(vals);g=[Q(1)]
    while vals:
        for i,u in enumerate(g):f[i]=add(f[i],scale(vals[0],u))
        vals=[add(w,scale(v,-1)) for v,w in zip(vals,vals[1:])]
        j=len(g)
        g=[(v-(j-1)*u)/j for v,u in zip([Q(0)]+g,g+[Q(0)])]
    return f
def make(a,b,e):
    M,A,U,J,q,c=parameters(a,b,e)
    P=interp([sample(n,a,b,e,U,c) for n in range(len(A)-2)])
    assert any(P[-1])
    den=lcm(*(u.denominator for w in P for u in w))
    C=Q(den,gcd(*(int(u*den) for w in P for u in w)))
    coeffs=[[str(int(u*C)) for u in w] for w in P]
    samples.cache_clear()
    return dict(id='V%d_%d%s'%(a,b,'+' if e>0 else '-'),order=len(A),a=a,b=b,sign=e,D=5,M=M,
                A=list(map(str,A)),U=list(map(str,U)),q=list(map(str,q)),J=list(map(str,J)),
                P=coeffs,C=str(C),C2=[str(C*C),'0'])
def directions(limit):
    # Enumerate both signs, retaining exactly those satisfying the theorem.
    for a in range(1,limit+1):
        for b in range(2*a):
            if gcd(a,b)!=1 or (a*a+b*b)**2>=20*a**4:
                continue
            for sign in (1,-1):
                try:
                    parameters(a,b,sign)
                except ValueError as exc:
                    if str(exc)!='q must be <1':
                        raise
                    continue
                yield a,b,sign

if __name__=='__main__':
    if len(sys.argv)>1:
        if len(sys.argv) not in (4,5):
            raise SystemExit('Usage: python generate.py [a b sign [out.json]]')
        w=make(*map(int,sys.argv[1:4]))
        if len(sys.argv)>4:Path(sys.argv[4]).write_text(json.dumps([w],indent=2),'utf8')
        else:print(json.dumps(w,indent=2))
    else:
        data=json.loads(Path(__file__).with_name('examples.json').read_text('utf8'))
        assert list(directions(6))==[(w['a'],w['b'],w['sign']) for w in data]
        for w in data:
            t=make(w['a'],w['b'],w['sign'])
            assert t==w,(w['id'],[k for k in t if t[k]!=w[k]])
        print('Table-free reconstruction:',len(data),'formulas,',sum(len(t['P']) for t in data),'pairs of coefficients')
