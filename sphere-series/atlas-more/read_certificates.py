"""Verify the rational telescopers (8) directly from the Markdown and JSON.
Uses only Python's standard library. This check starts at the stored T.
The other scripts also derive T from the sphere maps and check the bounds.
"""
from fractions import Fraction as Q
from math import comb,gcd,prod
from pathlib import Path
import re,json
HERE=Path(__file__).resolve().parent
def mul(a,b):return a[0]*b[0]+2*a[1]*b[1], a[1]*b[0]+a[0]*b[1]
def scale(a,r):return a[0]*r,a[1]*r
def power(a,n):
    v=(1,0)
    for i in range(n):v=mul(v,a)
    return v
def phi(*ds):
    return [Q(j,d) for d in ds for j in range(1,d) if gcd(j,d)==1]
def setup(name):
    if name=='A':
        return phi(4,4,4,2),phi(3),scale(power((-1,1),8),Q(-1,27)),(Q(-1,192),0)
    if name=='E':
        return phi(4,8,12,16),phi(2,3,5,7),scale(power((1,1),4),Q(2**20*3**3,5**5*7**7)),(Q(-4,3*3092376453120),0)
    if name=='G':
        return phi(4,8,12,16),phi(2,3,5,7),scale(power((1,1),8),Q(3**3,2**4*5**5*7**7)),(Q(2,3*3242591731706757120),0)
    if name=='J':
        return phi(8,14,16),phi(2,3,3,4,5,6),scale(power((1,1),8),Q(7**7,2**4*3**9*5**5)),(Q(-2,3*18999560927969280),0)
    if name=='K_minus':
        return phi(12,14,16),phi(2,3,7,8),scale(power((-1,1),20),2**18*3**3),(Q(-8,3*13212057600),0)
    if name=='M':
        return phi(2,4,8,12,14,16),phi(3,3,5,7,9),scale(power((17,-12),6),Q(-1,16*3**15*5**5)),(Q(-1,612018696179906019695001600),0)
    if name=='O':
        return phi(8,14,15,16),phi(2,3,4,5,6,11),scale(power((17,-12),6),Q(3**6*5**5*7**7,16*11**11)),(0,Q(-165888,2**70*3**6*5**2*7))
    if name=='N':
        return phi(2,4,8,12,14,16),phi(3,3,5,7,9),scale(power((3,-2),6),Q(-2**20,3**15*5**5)),(Q(1,3830311483078606848000),0)
    if name=='T24a':
        return phi(4,8,12,14,16),phi(2,3,5,5,6,7),scale(power((-1,1),16),Q(16,5**10)),(0,Q(16,3*2**57*3**3*5**2))
    raise ValueError(name)
def weights(name):
    doc=('GJ' if name in ['G','J'] else name)+'_zh.md'
    text=(HERE/doc).read_text(encoding='utf8')
    A=re.findall(r'^\|\s*(\d+)\s*\|\s*(-?\d+)\s*\|\s*(-?\d+)\s*\|\s*$',text,re.M)
    if name in ['G','J']:
        assert len(A)==32
        A=A[:16] if name=='G' else A[16:]
    assert [int(j) for j,a,b in A]==list(range(len(A)))
    return list(zip(*[(int(a),int(b)) for j,a,b in A]))
def hor(a,n):
    v=0
    for c in reversed(a):v=v*n+c
    return v
def regular(a):
    # Check a few initial values, then a positive translation of a.
    assert a[-1]==1
    for t in (0,1,2,4,8,16,32,64):
        if all(sum(a[i]*comb(i,j)*t**(i-j) for i in range(j,len(a)))>0 for j in range(len(a))):
            assert all(hor(a,n)!=0 for n in range(t))
            return
    raise ArithmeticError('Cannot certify the denominator')
def verify(name):
    D=json.loads((HERE/(name+'_certificate.json')).read_text(encoding='utf8'))
    assert D['order']=='ascending' and D['field']=='Q(sqrt(2))'
    A,U,q,k=setup(name)
    P=weights(name)
    assert len(A)==len(U)+5==len(P[0])+2
    def read(key):
        f=[list(map(Q,v)) for v in D[key+'_numerator']]
        g=list(map(Q,D[key+'_denominator']))
        assert len(f)==2
        regular(g)
        def rat(n):
            return scale((hor(f[0],n),hor(f[1],n)),1/hor(g,n))
        return rat,max(map(len,f))-1,len(g)-1
    T,t,d=read('T');R,r,e=read('R')
    assert R(0)==(0,0)
    # After multiplication by (n+1)^5 V(n) D_T(n) D_R(n) D_R(n+1).
    deg=max(t+len(A)+2*e, len(P[0])-1+5+d+2*e, len(A)+r+d+e)
    for n in range(deg+1):
        den=prod(n+u for u in U)
        rho=scale(q,prod(n+a for a in A)/((n+1)**5*den))
        W=scale(mul(k,[hor(f,n) for f in P]),prod(U)/den)
        assert all(a+b==c+l for a,b,c,l in zip(T(n),R(n),W,mul(rho,R(n+1))))
    print(name,'T',t,d,'R',r,e,'identity (8) verified, degree bound',deg)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O.')
    for key in ('A','E','G','J','K_minus','M','N','O','T24a'):verify(key)
