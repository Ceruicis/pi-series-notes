"""Exact calculations for N18, C and D. Python 3.10+, standard library.

Each calculation starts with the map and forms its full determinant. No
Jacobian expansion or table of translated indices is taken as input.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from math import prod
import sys

if not __debug__:
    raise RuntimeError("Run the checks without -O.")

# Laurent polynomials in five variables. For C the last variable is r,
# with r^2=1-U imposed after taking the indicated total derivatives.
origin = (0,)*5


class Poly(dict):
    def __add__(a,b):
        if not isinstance(b,dict):
            b = {origin:b}
        c = Poly(a)
        for k,v in b.items():
            c[k] = c.get(k,0)+v
            if not c[k]:
                del c[k]
        return c

    __radd__ = __add__

    def __neg__(a):
        return Poly({k:-v for k,v in a.items()})

    def __sub__(a,b):
        return a+(-b)

    def __rsub__(a,b):
        return (-a)+b

    def __mul__(a,b):
        if not isinstance(b,dict):
            return Poly({k:v*b for k,v in a.items()}) if b else Poly()
        c = defaultdict(int)
        for (i,j,k,h,l),u in a.items():
            for (p,q,r,s,t),v in b.items():
                c[i+p,j+q,k+r,h+s,l+t] += u*v
        return Poly({k:v for k,v in c.items() if v})

    __rmul__ = __mul__

    def __pow__(a,n):
        if n<0:
            ((k,v),) = a.items()
            return Poly({tuple(i*n for i in k):Q(v)**n})
        return prod((a for _ in range(n)), start=Poly({origin:1}))

    def __truediv__(a,b):
        return a*(b**-1 if isinstance(b,Poly) else Q(1,b))

    def __rtruediv__(a,b):
        return b*(a**-1)

    def diff(a,j):
        return Poly({k[:j]+(k[j]-1,)+k[j+1:]:v*k[j] for k,v in a.items() if k[j]})


variables = tuple(Poly({tuple(int(i==j) for j in range(5)):1}) for i in range(5))


def det(rows):
    @cache
    def minor(cols):
        row = rows[len(rows)-len(cols)]
        if len(cols)==1:
            return row[cols[0]]
        return sum(((-1)**j*row[i]*minor(cols[:j]+cols[j+1:])
                    for j,i in enumerate(cols) if row[i]), Poly())
    return minor(tuple(range(len(rows))))


def odd_det(f,Y):
    z = f+Y
    return det([[Poly()]*3+Y]+[[p.diff(i) for p in z] for i in range(5)])


def n18():
    r,u,k,h,w = variables
    s = w*(w+1)
    U,H = 1+r,1+(1+r)*w
    C = r*(6*s+1)
    f = [u-U,h-H,k*w**3-r*H+1]
    Y = [k*h*(C-h**2)-k**2*s**3+r**2*s*(u**2+u*U+U**2),
         U*(k*(C-h**2-h*H-H**2)+r*(r-1)*(r**2+1)),
         -U*(k*(w+1)**3+r*(r**2+H))]
    assert sum(a*b for a,b in zip(f,Y)) == (
        u*k*h*(C-h**2)+h*r*(r**4-1)-k**2*u*s**3+r**2*u**3*s)
    J = odd_det(f,Y)
    # In the trace, the last slot changes from w to s.
    s = variables[-1]
    p = [Poly(),s**0]
    for _ in range(2,1+max(a[-1] for a in J)):
        p.append(s*p[-2]-p[-1])
    N = sum(Poly({a[:4]+(0,):c})*p[a[-1]] for a,c in J.items())/(r*u*k*h*s)**2
    X = [-r*u**2/(k*h),1/(s*k*u),-r**4/(s*k*u),-1/s,h**2/(r*s),s**2*k/(r*h)]
    m = (1,1,1,2,2,3)
    assert prod(z**v for z,v in zip(X,m))==s**0
    assert Q(24,25)+1+Q(9,5)+Q(50,27)<6
    assert Q(9,4)*Q(5,9)**3<Q(484,125) and Q(9,4)*Q(20,9)**3>Q(16,125)
    return N, X, m


def reduce_c(poly):
    U,X,w,V,r = variables
    return sum((Poly({k[:4]+(k[4]%2,):v})*(1-U)**(k[4]//2)
                for k,v in poly.items()),Poly())


def case_c():
    U,X,w,V,r = variables
    T,H = U*(1+r)**4/(8*X), 8*X*(1-r)**4/U**5
    assert reduce_c(T*H)==U**0
    b,c,K = 1-r*H,T**2*(1-X),5+U*H**2
    q = U*r*H**2+(1-2*U)*H+r*(2-U)/U-2*T/U**2
    f,g = w-b,V-c
    Y,Z = (w+b)*(K-U*(w**2+b**2)),4/U**4-U*H**2*w**2/V
    z = [-U/V,U*X/V,-U**2/(16*X*w**2),-4*V/(U**4*w**2),U*w**2]
    m = (1,2,2,3,5)
    assert prod(t**v for t,v in zip(z,m))==U**0/4
    assert not reduce_c(w**2*(5-sum(z))-q**2-f*Y-g*Z)
    d = [f,g,q,Y,Z]
    J = reduce_c(det([[Poly(),Poly(),q,2*Y,2*Z],
                      [v.diff(4)-2*r*v.diff(0) for v in d]]+
                     [[v.diff(i) for v in d] for i in (1,2,3)]))
    N = -U*X*V*J.diff(4)/w**4
    assert len(J)==572 and len(N)==271
    assert Q(1,3)+Q(2,3)+Q(81,128)+1+Q(4,3)==Q(1523,384)<5
    return N,z,m


def case_d():
    r,p,q,y,w = variables
    x = (1+r)/2
    p0,d = x**5*(x-1),x*(1+w)
    a,t,j = x*(x-1),x**3*q,d-w
    W = 1-w**4+3*r*q*y*w-q*y**3
    f = [p-p0,y-d,t-j]
    Y = [W+(p+p0)*q**3*y,
         -x*a*(j*y*(y+d)+x**2*(1-w)*(1+w**2)),
         a*y*(x*(3*r*w-y**2)+(x-1)*(t**2+t*j+j**2))]
    delta = r*p*q*y*w
    X = [w**3/(r*q*y),w**2/(8*p*q),y**2/(r*w),-r**4*w**2/(8*p*q),
         -1/(r*q*y*w),-p*q**2/(r*w)]
    m = (1,3,4,5,7,8)
    assert prod(t**v for t,v in zip(X,m))==x**0/2**24
    assert sum(a*b for a,b in zip(f,Y))==delta*(3-sum(X))
    N = odd_det(f,Y)/delta**2
    assert len(N)==2710
    assert 241920*4*3**25==819904241585802240
    return N,X,m


def inverse(A):
    n = len(A)
    B = [[Q(v) for v in row]+[Q(j==i) for j in range(n)] for i,row in enumerate(A)]
    determinant = 1
    for i in range(n):
        k = next(k for k in range(i,n) if B[k][i])
        if k!=i:
            B[i],B[k] = B[k],B[i]
            determinant *= -1
        d = B[i][i]
        determinant *= d
        B[i] = [v/d for v in B[i]]
        for j in range(n):
            if j!=i:
                B[j] = [u-B[j][i]*v for u,v in zip(B[j],B[i])]
    return [row[n:] for row in B],abs(determinant)


def shifts(N,X,m,top,minor):
    dim = len(m)-1
    assert all(len(x)==1 for x in X)
    powers,coeff = zip(*(next(iter(x.items())) for x in X))
    assert all(not any(a[dim:]) for a in (*powers,*N))
    inv,determinant = inverse(list(zip(*[a[:dim] for a in powers[1:]])))
    assert determinant==minor and m[0]==1
    for a,v in N.items():
        z = [0]+[-sum(t*h for t,h in zip(row,a)) for row in inv]
        if any(int(j)!=j for j in z):
            continue
        z = list(map(int,z))
        h = (top-sum(z))//sum(m)
        e = tuple(t+h*x for t,x in zip(z,m))
        assert all(sum(i[j]*s for i,s in zip(powers,e))==-a[j] for j in range(dim))
        yield e, v*prod(Q(t)**j for t,j in zip(coeff,e))


# P in ascending powers, using the normalization in Pi Atlas.
weights = {
    'N18': [3150,78525,710953,2720602,4514108,2679752],
    'C': [35137127025,2015359608990,42056987420672,418682826993776,
          2306693490905248,7572956341190784,15186008965273088,
          18236599741032704,12039711752641792,3357589098461696],
    'D': [71223834907850625,5935091351486497200,202552763118641400780,
          3756685299022442494656,43203644905740142524528,332724528243838418428736,
          1799934275356184297090880,7046295288861982560846848,20306123508529395310212096,
          43377779526024356391511040,68503614513753454562918400,78891954480519499261591552,
          64372155300217117502078976,35240912728109746952863744,11605001835258229272084480,
          1736832479355464354627584],
}


def times_linear(p,a,b):
    # Polynomial coefficients of (a*n+b)*p.
    return [b*p[0]]+[a*u+b*v for u,v in zip(p,p[1:])]+[a*p[-1]]


def translate(p):
    """p(n+1)"""
    t = [p[-1]]
    for v in reversed(p[:-1]):
        t = times_linear(t,1,1)
        t[0] += v
    return t


def certify_c_tail():
    p = weights['C']
    u,v = p,translate(p)
    for b in [1]*5+[Q(3,2),Q(4,3),Q(5,3)]+[Q(i,5) for i in range(6,10)]:
        u = times_linear(u,1,b)
    for a in range(1,26,2):
        if a!=13:
            v = times_linear(v,1,Q(a,26))
    d = [x-y for x,y in zip(u,v)]
    assert d[-1]==0 and len(d)==22 and min(d[:-1])>0
    assert 13**13*20<2**6*3**3*5**18
    assert 35*10**9<p[0] and p[0]*20<40*10**9*19


def term(c, factors, P=(1,)):
    """Represent c*P(n)*product((a*n+b)_k**s) by linear factors."""
    ex = Counter()
    for a,b,k,s in factors:
        for i in range(min(0,k),max(0,k)):
            root = Q(b+i)/a
            h = s if k>=0 else -s
            c *= Q(a)**h
            ex[root] += h
    assert ex[0]>=0  # any apparent pole at n=0 cancels
    return c,ex,P


def sum_zero(parts, allow_half=False):
    den = Counter()
    for c,f,p in parts:
        den |= -f
    assert all(x>0 or (allow_half and x==Q(-1,26)) for x in den)
    result = Counter()
    for c,f,p in parts:
        g = den.copy()
        g.update(f)
        assert min(g.values(),default=0)>=0
        for x in g.elements():
            p = times_linear(p,x.denominator,x.numerator)
            c /= x.denominator
        for j,t in enumerate(p):
            result[j] += c*t
    assert not any(result.values())
    return sum(den.values()),max(result)


def check(label):
    fun,top,minor,base,groups = {
        'N18': (n18,7,8,6,[7,5,1,12,9,4,6,11,5,1]),
        'C': (case_c,9,2,5,[4,10,9,12,5,8,8,2,7,4,8,10,5]),
        'D': (case_d,24,4,3,[54,28,16,15,34,28,16,16,32,41,20,7,34,20,
                              20,16,36,21,22,28,11,34,28,16,17,32,35,9])
    }[label]
    N,X,m = fun()
    data = list(shifts(N,X,m,top,minor))
    assert sorted(Counter(sum(e) for e,c in data).items())==list(
        enumerate(groups,start=top-sum(m)+1))
    parts = []
    for e,c in data:
        j = sum(e)
        if j<0:
            assert any(v<0 for v in e)
        if j==-3 and label=='D':
            assert sum(v<0 for v in e)>=2
        a = Q(1,2) if label=='C' else 1
        mult = Q(base)**(-j) if label=='C' else Q(1,2*base**(j+3))
        parts.append(term(c*mult,[(sum(m),a,j+2,1)]+
                          [(i,1,v,-1) for i,v in zip(m,e)]))
    factors = {'N18':(2,3),'C':(2,3,5),'D':(3,5,8)}[label]
    h = {'N18':Q(-1,87480),'C':Q(75,10**10),'D':Q(1,16*3**25)}[label]
    parts.append(term(-h,[(v,1,v-1,-1) for v in factors], weights[label]))
    if label=='C':
        certify_c_tail()
    else:
        # Subtract R_n G(n+1)-G(n).
        rate = Q(1,base**sum(m)*(2**24 if label=='D' else 1))
        rat = [(sum(m),1,sum(m),1)]+[(i,1,i,-1) for i in m]
        g = [0,0,-24,201] if label=='D' else [0,0,Q(6,5)]
        den = [(1,1,1,-1)] if label=='D' else []
        den1 = [(1,2,1,-1)] if label=='D' else []
        parts += [term(Q(1),den,g),term(-rate,rat+den1,translate(g))]
    deg = sum_zero(parts,allow_half=label=='C')
    print(label,len(N),'Laurent monomials,',len(data),'shifts,',
          'all coefficients verified (denominator, degree bound) =',deg)


if __name__=='__main__':
    for label in sys.argv[1:] or weights:
        check(label)
