"""Exact edge checks and numerical sums for Nine series for 1/pi^2.

Run with Python 3.9 or later. No third-party modules are required.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from math import prod, factorial as fac
from pathlib import Path
from functools import lru_cache
import json

BASE = Path(__file__).resolve().parent
DATA = json.loads((BASE / 'series.json').read_text(encoding='utf8'))
h, q = F(1, 2), F(1, 4)


@lru_cache(None)
def rf(x, n):
    """Rising factorial, including the single negative shift in W1.1."""
    if n < 0:
        return 1 / rf(x+n, -n)
    return prod((x+j for j in range(n)), start=F(1))


def c(n):
    return rf(h, n)/fac(n)


def K(i, j, legendre):
    if legendre:
        return ((-1)**j * F(4)**(i-j) * c(i)**3 * c(j)**3 * fac(i+2*j)
                * rf(h,i-j) / rf(h,2*i+j))
    return (-1)**j * c(j)**3 * fac(i+j) * rf(h,2*i-j) / (4**(i+j)*fac(i)**3)


def staircase(n, p, r, legendre=False):
    """Pages 3-5. Return the sum of the actual horizontal and vertical edges."""
    total = F(0)
    for i in range(p*n, p*n+p):
        j = r*n
        if j == 0:
            continue
        k = K(i,j,legendre)
        if legendre:
            total += k*8*j**3*(3*i+1)/((i+2*j)*(4*i+2*j+1))
        else:
            total += k*j**3/(i+j)
    for j in range(r*n,r*n+r):
        i = p*(n+1)
        k = K(i,j,legendre)
        if legendre:
            total += k*i**3*(6*j+1)/((i+2*j)*(2*i-2*j-1))
        else:
            total += k*i**3*(6*j+1)/((i+j)*(4*i-2*j-1))
    return total


def chow(n):
    """Expand the beta moments of the three edges on page 6."""
    def d(k):
        return F(fac(4*k), 256**k*fac(k)**4)

    def moment(i,j):
        return F(fac(3*n+i)*fac(5*n+j),fac(8*n+i+j+1))

    def quad(i,j,weights):
        return sum(w*moment(i+k,j) for k,w in enumerate(weights))

    first = n**3*(moment(-1,0)-moment(0,-1)/2) if n else F(0)
    second = 2*n**3*d(2*n+1)/d(2*n)*quad(0,1,[4,-8,3])
    third = -64*(2*n+2)**3*d(2*n+2)/d(2*n)*quad(1,3,[1,-4,2])
    return 128**n*d(2*n)*c(n)**3*(first+second+third)


def reflection(n):
    """Integrate the three folded moments on page 7."""
    def moment(j,k):
        return rf(h,j)*fac(k)/(2*rf(h,j+k+1))
    a = rf(F(1,6),n)*rf(h,n)*rf(F(5,6),n)/fac(n)**3
    t = (n+F(1,6))*(n+h)*(n+F(5,6))
    w = 7*n**3*moment(0,3*n-1) if n else F(0)
    w += t*F(27,125)*(7*moment(0,3*n)-27*moment(2,3*n))
    return a*a*F(3,5)**(6*n)*w


def wronskian(n):
    """Compute Q and T divided by B(3/4,1/4) from uncombined beta integrals."""
    def beta(a,b):
        return rf(3*q,a)*rf(q,b)/rf(F(1),a+b)

    def coeff(i,j):
        return (-q)**(i+j)*(rf(q,i)*rf(3*q,j)/(fac(i)*fac(j)))**2

    Q = 2*n**2*coeff(n,n)*(beta(n-1,n)+beta(n-1,n+1)) if n else F(0)
    T = 2*(n+1)**2*coeff(n+1,n)*(beta(n-1,n+1)+beta(n-1,n+2))
    return Q+T


def mixed(n):
    """Integrate the mixed solution on page 9, dividing the integral by pi."""
    def E(k, extra=0):
        j = 2*n+k
        a,b = n+k-1+extra, 2*n+1
        return ((-q)**n * rf(h,n)**3 * c(j)**3
                / (fac(n)*rf(3*q,n)*rf(5*q,n))
                * rf(h,a)*rf(h,b)/fac(a+b))
    return (2*n)**3*E(0)-(n+h)**3*sum(E(k,s) for k in (0,1) for s in (0,1))


def path(n):
    def X(i):
        return i*(i+h)

    def B(i,j):
        return rf(h,i)**3*rf(h,j)**3*rf(h,i+j)/(fac(i)*fac(j)*fac(i+j)**3)

    if n:
        outer = sum((X(n+j)-X(j))*B(n,j) for j in range(n))
        inner = sum((X(2*j)-X(j))*B(j,j)+(X(2*j+1)-X(j))*B(j+1,j) for j in range(n))
        if outer != inner:
            raise ArithmeticError("Unequal path sums")
    return (X(2*n)-X(n))*B(n,n)+(X(2*n+1)-X(n))*B(n+1,n)


EDGES = {
    'M1.1': lambda n: 16*staircase(n,1,1),
    'M2.1': lambda n: 768*staircase(n,2,1),
    'M1.2': lambda n: 768*staircase(n,1,2),
    'L2.1': lambda n: 105*staircase(n,2,1,True),
    'S1': lambda n: 1920*chow(n),
    'S3': lambda n: 375*reflection(n),
    'W1.1': lambda n: 128*wronskian(n),
    'S7': lambda n: 512*mixed(n),
    'D1': lambda n: 32*path(n),
}


def dec(x):
    r = F(x)
    return D(r.numerator)/r.denominator


def check(row):
    key = row['id']
    a, b = [list(map(F,row[k])) for k in ('upper','lower')]
    p = list(map(int,row['polynomial']))
    rho = F(row['rho'])
    def weight(n):
        z = 0
        for v in p:
            z = n*z+v
        return z

    for n in range(16):
        term = rho**n * prod(rf(x,n) for x in a)/prod(rf(x,n) for x in b)*weight(n)
        if term != EDGES[key](n):
            raise ArithmeticError((key,n,term,EDGES[key](n)))

    pi = D('3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628')
    term, total = D(1), D(0)
    aa, bb = list(map(dec,a)), list(map(dec,b))
    ratio = dec(rho)
    for n in range(480):
        total += term*weight(n)
        term *= ratio*prod(n+x for x in aa)/prod(n+x for x in bb)
    target = dec(row['coefficient'])*D(row['radicand']).sqrt()/pi**row['pi_power']
    error = abs(total/target-1)
    if error >= D('1e-65'):
        raise ArithmeticError((key,error))
    print(f"{key:5s}  16 exact terms agree    relative difference {error:.2E}")


if __name__ == '__main__':
    getcontext().prec = 85
    if len(DATA) != 9 or set(EDGES) != {r['id'] for r in DATA}:
        raise ValueError("Unexpected catalogue")
    for entry in DATA:
        check(entry)
