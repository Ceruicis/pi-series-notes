"""Check N15 by exact arithmetic. Python 3.10+, standard library only.
Run without -O. No external data, network, or numerical approximations.
"""
from fractions import Fraction as Q
from functools import cache
from math import comb, prod
from collections import defaultdict

if not __debug__:
    raise RuntimeError("Run without -O to enable identity checks.")

# Sparse polynomials in x, r, t, y, in lexicographic order.
E = (0, 0, 0, 0)

class Poly(dict):
    def __add__(a,b):
        if isinstance(b,int): b = {E:b}
        c = Poly(a)
        for k,v in b.items():
            c[k] = c.get(k,0)+v
            if not c[k]: del c[k]
        return c
    __radd__ = __add__
    def __neg__(a): return a*(-1)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if isinstance(b,int):
            return Poly({k:v*b for k,v in a.items()}) if b else Poly()
        c = defaultdict(int)
        for (i,j,k,l),v in a.items():
            for (s,h,m,n),w in b.items():
                c[i+s,j+h,k+m,l+n] += v*w
        return Poly({k:v for k,v in c.items() if v})
    __rmul__ = __mul__
    def __pow__(a,n): return prod([a]*n,start=Poly({E:1}))
    def diff(a,i):
        return Poly({k[:i]+(k[i]-1,)+k[i+1:]:v*k[i] for k,v in a.items() if k[i]})
    def divrem(a,b):
        # Long division in x. The exact-division calls below also check the remainder.
        d = max(b)
        v = Poly()
        while a:
            k = max(a)
            e = tuple(i-j for i,j in zip(k,d))
            if min(e)<0: break
            assert a[k] % b[d] == 0
            w = Poly({e:a[k]//b[d]})
            a = a-b*w
            v = v+w
        return v,a
    def __floordiv__(a,b):
        q,r = a.divrem(b)
        assert not r
        return q

x,r,t,y = [Poly({tuple(int(i==j) for j in range(4)):1}) for i in range(4)]

def vector():
    B = y+1
    H = y*y-y-1
    A = B-t
    C = y*H*t-(4*y-5)*B
    D = t*B*(y-1)**2
    F = 4*x*(x-1)+C*r
    G = D*r-A*(x-1)
    q = (-t*t*y*H+t*(y**4+2*y**3+4*y*y-13)-4*y**3-11*y*y+7
         -4*(t*(y*y+y-3)+B)*x-4*t*B*(3*y-4)*r)
    L = 16*B*(1-x-r)*(4*x*x-t*(x+r))*(t*t*H*H*r-B*B)
    K = L-r*q*q
    # Reduce in x, then solve K = F*M + G*N with deg_x N <= 1.
    _,v = K.divrem(F)
    v1 = v.diff(0)
    v0 = v-(x-1)*v1
    assert not v1.diff(0) and not v0.diff(0)
    e = r*(4*D*D*r + A*(4*D+C*A))
    n0 = (4*(D*r+A)*v0-A*C*r*v1)//e
    n1 = (4*(A*v0+D*r*v1))//e
    N = n0+n1*(x-1)
    M = (K-G*N)//F
    assert not (F*M+G*N+r*q*q-L)
    return [F,r*M,G,r*N,-r*q]

def jacobian():
    a = [[f]+[f.diff(i) for i in range(4)] for f in vector()]
    @cache
    def det(cols):
        k = 5-len(cols)
        if k==4: return a[k][cols[0]]
        return sum((-1)**j*a[k][c]*det(cols[:j]+cols[j+1:])
                   for j,c in enumerate(cols) if a[k][c])
    return det(tuple(range(5)))

# In Z[u,y] with y^2=(1-5u)(y+1), multiply a+b*y by c+d*y.
# Here the symbol x is reused for the single variable u.
def coefficients(m=5):
    # The returned scalar of each monomial includes the factor 4^(b+4).
    # Its common denominator 4^4 * 8^5 * m^6 is restored in term().
    J = jacobian()
    assert len(J)==2261
    assert m in (1,5)
    eps = (m-3)//2
    v = 1-m*x
    def mul(a,b,c,d):
        z = v*b*d
        return a*c+z,a*d+b*c+z
    a,b = x**0,Poly()
    for _ in range(9): a,b = mul(a,b,1+v,-1)  # multiply by 1/(y+1)
    for _ in range(5): a,b = mul(a,b,1+eps,1)  # multiply by y+1+eps
    factors = []
    for _ in range(1+max(k[3] for k in J)):
        factors.append([(k[0],c) for k,c in b.items()])
        a,b = mul(a,b,0,1)
    L = defaultdict(int)
    for (k,l,b0,j),c in J.items():
        for i,v in factors[j]:
            L[i-4,b0-4,k-5,l-5] += c*v
    L = [(i,b,k,l,v*4**(b+4)) for (i,b,k,l),v in L.items() if v]
    assert len(L)==(1359 if m==5 else 1360)
    assert all(-4<=i<=7 and -4<=b<=3 and -5<=k<=0 and -3<=l<=3
               for i,b,k,l,v in L)
    return L

@cache
def central(n):
    return comb(2*n,n) if n>=0 else 0

@cache
def C4(n):
    # 4^n (5/2)_n/n!, with negative subscripts interpreted as zero.
    return central(n)*(2*n+1)*(2*n+3)//3

@cache
def binomial(m,k):
    if k<0:return 0
    if m<0:return (-1)**k*comb(k-1-m,k)
    return comb(m,k)

def B(n,m=5):
    return Q(central(n)*central(2*n)**2*central(3*n)*comb(5*n,n),4**(8*n)*(16*m*m)**n)

def term(L,n,m=5):
    # Multiply by 4^(8n+18) before summing so all operations in the loop are integral.
    z = 0
    for i,b,k,l,v in L:
        h = 3*n-2-b-k-l
        j = C4(2*n-i)*C4(2*n-b)*C4(h)
        z += v*j*binomial(5*n-2*b-k-l-2,n-1-l)*4**(20+i+2*b+k+l)
    return Q(C4(n)*z,4**(8*n+18)*(16*m*m)**n*4**4*8**5*m**6)

def weight(n):
    P = 450+10665*n+97400*n**2+376975*n**3+630750*n**4+376200*n**5
    return Q(2*P,(3*n+1)*(2*n+1)*(3*n+2))

def denominator(n):
    return ((n+1)**4*(n+2)**2*(2*n+1)*(2*n+3)*(5*n-1)
            *prod(3*n+i for i in (1,2,4,5))*prod(4*n-i for i in (1,3,5,7)))

def verify():
    L = coefficients()
    print("Polynomial identity, Jacobian and trace checked.")
    a = Q(0)
    values = [a]
    for n in range(113):
        a += term(L,n)-B(n)*weight(n)/1536
        values.append(a*denominator(n+1)/B(n+1))
    for _ in range(22):
        values = [b-a for a,b in zip(values,values[1:])]
    if len(values)!=92 or not values[0] or len(set(values))!=1:
        raise ArithmeticError('The order-23 finite difference test failed.')
    print("The 22nd differences agree. All 91 differences of order 23 vanish.")
    assert B(0)*weight(0)==450 and B(1)*weight(1)==Q(111933,8192)
    assert Q(125,4096)*32<1 and Q(125,4096)*Q(3,2)**5<Q(1,4)
    print("N15 checked exactly, including the initial terms.")

if __name__=="__main__": verify()
