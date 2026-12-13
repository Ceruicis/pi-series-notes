"""Exact identities in the proof of Chow's series with constant 16807.

Run with Python 3 and SymPy. No numerical quadrature is used.
"""

from functools import lru_cache
from itertools import permutations
from math import prod

import sympy as sp
from sympy.polys.rings import ring


def H(t):
    return 4*t**3 - 3*t


def projected_determinant():
    """Return v**2*z**3 times the projected J/2, using x,y for X,Y."""
    R, x, y, u, v, z = ring("x,y,u,v,z", sp.QQ)
    D = (1 - x*x)*(1 - y*y)
    h = 2*(1 + x*y)
    F1 = x + 2*u*y*(x + y)
    F2 = v + 2*u*H(y) + 4*x*y - 3
    C = 4*x**2 - 3 + 2*u*(x + y)*(4*y**2 - 3)
    # uvz times the factorization of L.
    lhs = u*v*z*(7 - 2*u*H(y) - v - z) - 2*H(x)
    rhs = -2*C*F1 + u*F2*(4*(x+y)**2 - v*z) + u*v*(4*D - (z-h)**2)
    assert lhs == rhs
    assert h**2 - 4*D == 4*(x+y)**2

    # For a column based on P/d, multiply all six entries by d**2.
    def column(P, d, w):
        return [w*P*d/2] + [d*P.diff(t) - P*d.diff(t) for t in R.gens]

    cols = [
        column(F1, R.one, 0), column(z*F2, R.one, 2),
        column(-2*C, u*v, 2), column(4*(x+y)**2 - v*z, v*z, 0),
        column(D, R.one, 2), column(z-h, R.one, 1),
    ]
    det = R.zero
    for p in permutations(range(6)):
        parity = sum(i > j for k, i in enumerate(p) for j in p[k+1:])
        term = (-1)**parity
        for j, i in enumerate(p):
            if not cols[j][i]:
                break
            term *= cols[j][i]
        else:
            det += term

    @lru_cache(None)
    def moment(t, j):
        if j < 3:
            return (R.one, R.zero, R.one/2)[j]
        return (3*moment(t, j-2) + t*moment(t, j-3))/4

    averaged = sum(c*moment(x, i)*moment(y, j)*u**k*v**l*z**m
                   for (i, j, k, l, m), c in det.items())
    # The two cleared denominators contribute (uv)^2 (vz)^2.
    return sp.cancel(-averaged.as_expr()/(2*u*v*z).as_expr())


def degree_identities():
    """Check the elimination and the local determinant at both signs."""
    y, u = sp.symbols("y u")
    x = -y**2/(1+y)
    v = 3 - H(y) - 4*x*y
    assert sp.cancel(v - (1+y)*(3-4*x*x)) == 0
    assert sp.cancel(v.diff(y) - 3 + 4*y**3*(4+3*y)/(1+y)**2) == 0
    assert v.subs(y, -sp.S.Half) == 1
    x, y, v = sp.symbols("x y v")
    F = sp.Matrix([x + 2*u*y*(x+y), v + 2*u*H(y) + 4*x*y - 3])
    for t in (-sp.S.Half, sp.S.Half):
        point = {u: t, v: 1, x: -t, y: -t}
        assert F.subs(point) == sp.zeros(2, 1)
        real = F.jacobian([x, y]).subs(point)
        imag = (F.jacobian([u, v])*sp.diag(u, v)).subs(point)
        assert -real.det()*imag.det() == 2
        for sign in (-1, 1):
            s = sign*sp.Rational(3, 4)
            c = 2*(1+t**2) - 2*s
            assert sp.sign(2-c) == sign and 2+c > 0


def weights():
    """Check the projected polynomial and the two partial sums for all n."""
    a, b, A, B, w, p = sp.symbols("a b A B w p")  # w=1/v and p=1/z
    K = ((42+40*b-9*a-28*a*b)*w*p**2 - 4*a*b*w*p
         + (6*a-15*a*b+6*b*A-26*a*B-6*a*a*b+12*a*b*b+8*a*a*B)*p
         + 3*b*A + (6*A+2*a*a)*B)
    x, y, u, v, z = sp.symbols("x y u v z")
    target = (8*x**2-28*x*y + z*(6+2*x**2-4*x*y)
              + ((6+3*z-6*x**2)*y-9*x)/u
              + v*z*(42-15*x*y+6*x/u+u*(40*y-26*x+12*x*y**2)))
    assert sp.cancel(projected_determinant()-target) == 0
    K0 = K.subs({a: x/(u*v*z), b: u*y, A: (u*v*z)**-2, B: u**2,
                 w: 1/v, p: 1/z})
    assert sp.cancel(v**2*z**3*K0 - target) == 0

    n = sp.Symbol("n")
    shifts = [1, n, n*(n-sp.S.Half)]
    totals = [0, 0]
    for (i, j, k, l, m, r), c in sp.Poly(K, a, b, A, B, w, p).terms():
        assert i*k == j*l == 0 and k <= 1 and l <= 1
        d = i+j+2*k+2*l-m-r
        assert -3 <= d <= 4
        ratio = (prod(8*n+t for t in range(1, 3-d)) if d <= 2
                 else 1/prod(8*n-t for t in range(d-2)))
        multiplier = (shifts[i]*shifts[j]*n**(2*(k+l))
                      / (sp.rf(2*n+1, m)*sp.rf(2*n+1, r)))
        totals[int(d > 0)] += 196*7**sp.Integer(d)*c*ratio*multiplier
    assert sp.cancel(totals[0] - 96*(4*n+1)*(8*n+1)*(89*n+15)/(2*n+1)) == 0
    assert sp.cancel(totals[1] + 1029*n*n*(62*n-1)/(2*n+1)) == 0
    assert sp.cancel(sum(totals)*(2*n+1) -
                     (209610*n**3 + 149637*n**2 + 25824*n + 1440)) == 0
    assert K.subs({a: 0, b: 0, A: 0, B: 0}) == 42*w*p**2
    assert 196*42*sp.factorial(5)/(2*7**3) == 1440


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the exact checks are enabled.")
    degree_identities()
    weights()
    print("Chow 16807: factorization, local determinants, projection and weights verified.")
