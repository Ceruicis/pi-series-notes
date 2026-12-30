"""Exact two-variable differential certificate and diagonal reduction for O-."""
import ohorn as oh
from n6proof import Q,QP,X,mul,inverse,sgn
from fractions import Fraction
from math import prod
from pathlib import Path
from collections import defaultdict
import json,sys
def read(name):
    return json.loads(Path(__file__).with_name(name+'.json').read_text(encoding='utf8'))
def fq(z):
    z=Fraction(z);return Q(z.numerator,z.denominator)
info=read('O_target')
A=[fq(i) for i in info['A'].split(',')]
U=[fq(i)-1 for i in info['B'].split(',')]
P=[QP(list(map(int,info[z].split(',')))) for z in ('P','P1')]
q=list(map(fq,info['qParts']))
C=Q(int(info['constant'][0]))
assert info['constant'][1]==1
h0=prod((X+u)/u for u in U)
fa=prod(X+u for u in A)
fb=(X+1)**5*prod(X+u for u in U)
T=oh.defT([0]*10+[3])
D=read('O_horizontal')
leading=fq(D['singular_coefficient'])
def horizontal():
    from collections import defaultdict
    d={}
    for b,name in enumerate(('T','Q')):
        for i,L in enumerate(D[name]):
            for j,k,v in L:
                assert j+k<=1+b-sum(T[i])
                assert (b,i,j,k)not in d
                d[b,i,j,k]=v
    L=sum(d.get((0,i,1-sum(T[i]),0),0)*(-8)**(i//2)*
          prod(Fraction(a)**z for (a,b,s,c),z in zip(oh.gam,T[i])if z)for i in range(0,6,2))
    assert fq(L)==leading==165888
    V=defaultdict(int)
    for h,v in zip(oh.eq(T,1,list(d)),d.values()):
        for k,u in h.items():V[k]+=v*u
    assert not any(V.values())
    print('O-: six coefficient identities verified. Leading coefficient',leading,flush=True)
def poch(x,j):
    a=0 if j>=0 else j
    return prod((x+i for i in range(a,a+abs(j))),start=QP([1]))
def gamratio(t,r,s,ell):
    num=QP([Q(864)**r*Q(27,256)**s])
    den=QP([1])
    for (a,b,e,c),w in zip(oh.gam,t):
        z=a*r+b*s+e*w
        f=poch((2*a+3*b)*X+fq(c),z)
        if z*e>0:num*=f
        else:den*=f
    num*=poch(6*X+Q(1,2),ell)
    den*=poch(6*X+1,ell)
    assert den(0)
    return num,den
def verify_ratio():
    from math import gcd
    def phi(*ds):return sorted(Q(j,d) for d in ds for j in range(1,d) if gcd(j,d)==1)
    assert sorted(A)==phi(8,14,15,16)
    assert sorted(U)==phi(2,3,4,5,6,11)
    assert C==2**70*3**6*5**2*7
    num,den=gamratio(T[0],2,3,6)
    o=[Q(1),Q(0)]
    for i in range(6):o=mul(o,[17,-12])
    assert all(v==w*Q(3**6*5**5*7**7,16*11**11) for v,w in zip(q,o))
    assert all(a*num*fb==b*den*fa for a,b in zip(o,q))
    assert sgn(q[0],q[1])==1 and sgn(q[0]-1,q[1])==-1
    assert all(sgn(P[0][j],P[1][j])>0 for j in range(24))
def constant_term():
    a0=[Q(1),0]
    pw=[a0]
    for k in range(6):pw.append(mul(pw[-1],[17,-12]))
    U0=[]
    for j0,(i,j) in enumerate(oh.reps):
        for b,off,W in [(0,0,[-8,6]),(0,1,[1,0]),(1,0,[17,-12])]:
            for d in range(2):
                a=b+d
                ell=next(e for e in range(6)if (e+a+i)%3==0 and (e-off-j)%2==0)
                r=(ell+a+i)//3;s=(ell-off-j)//2
                num,den=gamratio(T[j0],r,s,ell)
                L=D['T' if b else 'Q'][j0]
                R=sum(w*(2*X+r)**u*(3*X+s)**v for u,v,w in L)
                num*=R*(12*X+2*ell+1 if b else 1)
                g=num.gcd(den);num=num//g;den=den//g
                W1=[a*Q((-1)**d,3)for a in mul(W,pw[ell])]
                U0.append(([num*w for w in W1],den))
    d=QP([1])
    for w,e in U0:d=d*(e//d.gcd(e))
    d=d/d.leading_coefficient()
    w=[sum(U[i]*(d//e)for U,e in U0)for i in range(2)]
    g=w[0].gcd(w[1]).gcd(d)
    return [r//g for r in w],d//g
def check_arc():
    R=Q(19,2);Z=Q(9,32)
    assert sgn(Z-17*R,12*R)>0
    assert 512/R**3 + 729*R**3*Z**2/2**17<1
    assert 512/R**3 + 729*R**3*(R-8)**2/(81*2**17)<1
    assert (R-8)/(R+1)<Z<(R+8)/(R-1)
def solve(W,D,sign):
    z=inverse(q);R=[QP([]),QP([])];v=[Q(0),Q(0)];B=QP([1])
    G=[f*h0-u*D for f,u in zip(W,mul(P,[0,sign*leading/C]))];D0=D*h0
    for i in range(D.degree()+5):
        R=[a+B*((b*D(i)-a(i))/B(i))for a,b in zip(R,v)]
        v=mul(z,[(a(i)/D0(i)+b)*fb(i)/fa(i) for a,b in zip(G,v)])
        B*=X-i
    Z=mul(q,[fa*f(X+1) for f in R])
    diff=[a*fb*D*D(X+1)-D0*(b*D-fb*D(X+1)*f)for a,b,f in zip(G,Z,R)]
    print('exact remainder degrees',[u.degree()for u in diff],flush=True)
    assert not any(diff) and all(f(0)==0 for f in R)
    g=D.gcd(R[0]).gcd(R[1])
    return [r//g for r in R],D//g
def finish(W,d,export=False):
    R,E=solve(W,d,-1)
    r=622854144*X**4*QP([136,-4970,59819,-172180,-1487520,8133120])
    e=(8*X-1)*(16*X-1)*(14*X-1)*(15*X-2)*(12*X+1)*(15*X-1)*(8*X-3)
    assert not R[1] and R[0]*e==r*E
    for den in (d,E):
        assert den.leading_coefficient()==1
        for f,k in den.factor()[1]:
            assert f.degree()==1
            v=-f[0]/f[1]
            assert v<0 or v.denominator!=1
    def dump(x):return [str(u)for u in x.coeffs()] or ['0']
    cert={'field':'Q(sqrt(2))','order':'ascending','T_numerator':[dump(v)for v in W],
          'T_denominator':dump(d),'R_numerator':[dump(v)for v in R],'R_denominator':dump(E)}
    if export:Path(__file__).with_name('O_certificate.json').write_text(json.dumps(cert,indent=2)+'\n',encoding='utf8')
    else:assert read('O_certificate')==cert
    print('O- diagonal and rational certificate verified.')
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions.')
    horizontal()
    verify_ratio()
    check_arc()
    W,d=constant_term()
    print('degrees',W[0].degree(),W[1].degree(),d.degree(),flush=True)
    finish(W,d,'--export' in sys.argv)
