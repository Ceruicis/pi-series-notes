"""Exact algebra checks for the three-dimensional proof at z = -1/48.

Run with Python 3 and SymPy. The intersection estimates and limiting
argument in the flux formula are analytic and are not checked here.
"""
from collections import Counter
from decimal import Decimal, localcontext
from math import factorial
from itertools import product

import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")

Q = sp.Rational
h, b, c, n = sp.symbols("h b c n")
ell = h**3/3 - h*b + c
s = {-2: c**2 - 2*b, -1: c, 0: sp.Integer(4), 1: h, 2: h**2 - 2*b, 3: 3*ell}
for k in (4, 5):
    s[k] = sp.expand(h*s[k-1] - b*s[k-2] + c*s[k-3] - s[k-4])


def equal(left, right):
    error = sp.cancel(left - right)
    assert error == 0, error


def power_derivative(j, k):
    """E_j applied to the k-th power sum."""
    return k*(s[j+k] - s[j]*s[k]/4)


def E(j, f):
    # b = (h^2-s_2)/2 and c = s_{-1} on the torus.
    dh = power_derivative(j, 1)
    db = h*dh - power_derivative(j, 2)/2
    dc = power_derivative(j, -1)
    return sp.diff(f, h)*dh + sp.diff(f, b)*db + sp.diff(f, c)*dc


def T(j, f):
    return E(-1, h)*E(j, f) - E(j, h)*E(-1, f)


def vector_fields():
    p = sp.symbols("p1:5")
    for j in (-1, 1, 2):
        sj = sum(x**j for x in p)
        components = [x**j - sj/4 for x in p]
        equal(sum(components), 0)
        equal(sum(x*sp.diff(u, x) for x, u in zip(p, components)), 3*j*sj/4)

    a = 4 - h*c/4
    U, delta = {}, {}
    for j in (1, 2):
        equal(T(j, h), 0)
        aj = E(j, h)
        U[j] = sp.expand(T(j, ell))
        # Product rule for div(a E_j - a_j E_{-1}).
        delta[j] = sp.expand(E(j, a) + a*3*j*s[j]/4
                             - E(-1, aj) + aj*3*c/4)
        equal(U[j], a*(s[j+3] - s[j]*s[3]/4) - aj*(s[2] - c*s[3]/4))
        equal(delta[j], (3*j+1)*a*s[j]/4 + (j+3)*c*aj/4
              - (j+1)*E(j-1, h))
    equal(T(2, b), -U[1])
    equal(delta[1].subs(h, 0), -2*b*c)
    equal(delta[2].subs(h, 0), -8*b + 15*c**2/4)
    equal(U[1].subs(h, 0), 4*b**2 - 16 - 3*b*c**2/2)
    equal(U[2].subs(h, 0), -8*b*c + 9*c**3/4)
    print("Tangency, divergence and the h=0 table (4)-(5): OK")
    return U, delta


def divisibility(U, delta):
    # Strip off ell^(4n-2) after differentiating the two scalar weights.
    A, B, C = 8*n+1, 4*n, -(3*n+1)/8
    equal(4*n*A, (8*n+1)*B)
    equal((6*n+2)*A, (9*n+3)*B - 16*(2*n+1)*C)
    Z = (A*ell**2*delta[1] + (B*b+C*ell**2)*ell*delta[2]
         + 32*n**2*ell*U[1] + (B*(4*n-1)*b+C*(4*n+1)*ell**2)*U[2])
    product_rule = (A*(ell**2*delta[1]+4*n*ell*U[1])
                    + B*(b*ell*delta[2]+ell*T(2, b)+(4*n-1)*b*U[2])
                    + C*(ell**3*delta[2]+(4*n+1)*ell**2*U[2]))
    equal(Z, product_rule)
    lam = 3*(3*n+1)*(3*n+2)/8
    equal(Z.subs(h, 0), -512*n**2*c - lam*c**5)
    # Exact polynomial divisions, including the exceptional n=0 case.
    numerator = sp.Poly(Z + 512*n**2*ell + lam*ell**5, h, b, c, n)
    R = numerator.exquo(sp.Poly(h, h, b, c, n, domain=sp.QQ))
    R0 = sp.Poly(R.as_expr().subs(n, 0), h, b, c)
    R0.exquo(sp.Poly(ell**2, h, b, c))
    assert R.degree(n) == 2
    assert {i+2*j+3*k for i, j, k, _ in R.monoms()} <= {2, 6, 10, 14}
    q_ratio = -(3*n+1)*(3*n+2)*(3*n+3)/(4096*(n+1)**3)
    equal(512*(n+1)**2*q_ratio, -lam)
    equal(27*Q(4, 3)**4/4096, Q(1, 48))
    print("Product rule, exact divisions and q recurrence (6)-(8): OK")
    return R


def projection(R):
    # Directly project every monomial, independently of the two point tables.
    p = sp.symbols("p1:5")
    elem = [sp.Poly(sp.symmetric_poly(j, *p), *p) for j in (1, 2, 3)]
    average = sp.Integer(0)
    for (i, j, k, d), coefficient in R.terms():
        term = elem[0]**i * elem[1]**j * elem[2]**k
        for powers, mult in term.terms():
            residues = {e % 3 for e in powers}
            if len(residues) == 1:
                r = residues.pop()   # product(p_i)^r = 1
                average += (coefficient*mult*n**d
                            * sp.prod(x**(e-r) for x, e in zip(p, powers)))
    L = sum(x**3 for x in p)/3
    a = (228*n**2+87*n+5)/2
    d = 4*n*(4*n-1)/3
    equal(average, a*L**2 + d*sum(x**6 for x in p))
    print("Full cube-root projection (9): OK")
    return a, d


def tables(R, U, delta):
    # Compute in Q(sqrt(-3)) and retain all 27 substitutions at each point.
    w = (-1 + sp.I*sp.sqrt(3))/2
    roots = (1, w, sp.expand(w**2))
    r = (2, -1, -1)
    c0 = h*b - h**3/3
    B = b*((4-h*c/4)*(h*c-5-h**2*s[2]/3) + s[2]**2/4)
    equal((b*U[2]-h*B).subs(c, c0), 0)
    equal((R.as_expr()-4*n*(4*n-1)*B).subs(c, c0), 0)
    table = ((32, 8, -19), (0, 0, 6))
    total = 0
    for a, d, f in product(range(3), repeat=3):
        H = sp.expand(roots[a]*r[d] - roots[-a]*r[f])
        B0 = r[a]-r[d]*r[f]
        z = sp.expand(B.subs(c, c0).subs({h: H, b: B0}))
        equal(sp.re(z), table[int(a != 0)][int(d != 0)+int(f != 0)])
        total += z
    equal(total/27, Q(4, 3))

    rows = {
        (4, 6): (1, (0, 0, 0, Q(1, 4))),
        (1, 0): (12, (Q(9, 2), 9, 0, 1)),
        (-2, 3): (6, (0, Q(9, 2), Q(27, 2), Q(-1, 2))),
        (1+3*w, -3): (8, (Q(27, 14), Q(-27, 7), Q(81, 7), Q(-1, 14))),
    }
    counts = Counter()
    totals = [0]*4
    for i, j, k in product(range(3), repeat=3):
        p = [roots[v % 3] for v in (i, j, k, -i-j-k)]
        H = sp.expand(sum(p))
        B0 = sp.expand(sp.symmetric_poly(2, *p))
        vals = {h: H, b: B0, c: sp.conjugate(H)}
        equal(ell.subs(vals), Q(4, 3))
        for u in U.values():
            equal(u.subs(vals), 0)
        key = (H if H.is_real else 1+3*w, B0)
        counts[key] += 1
        for t, expr in enumerate((delta[1], delta[2], b*delta[2], sp.Integer(1))):
            v = sp.expand_complex(expr.subs(vals)/H)
            equal(sp.re(v), rows[key][1][t])
            totals[t] += v
    assert counts == Counter({k: row[0] for k, row in rows.items()})
    for val, target in zip(totals, (Q(18, 7), Q(27, 7), Q(45, 7), Q(9, 28))):
        equal(val/27, target)
    print("Both 27-point tables for (9): OK")


def summation(a, d):
    ratio = 4*9*n*(n-1)/(4*n*(4*n-1))
    equal(ratio, 9*(n-1)/(4*n-1))
    P = 252*n**2+63*n+5
    equal(a+d*ratio, P/2)
    equal(a.subs(n, 0), P.subs(n, 0)/2)
    assert d.subs(n, 0) == 0
    assert 4096*3**4 == 24**4
    # Compare the unweighted factorial and Pochhammer ratios.
    lhs = sp.prod(4*n+j for j in range(1, 5))*sp.prod(3*n+j for j in range(1, 4))
    shifts = (Q(1, 2), Q(1, 3), Q(2, 3), Q(1, 4), Q(3, 4))
    equal(lhs/(-24**4*(n+1)**7), -sp.prod(n+t for t in shifts)/(48*(n+1)**5))
    print("Constant terms, quadratic weight, normalization and rate: OK")


def numerical_check():
    # Independent diagnostic from the factorial series and Machin's formula.
    def atan_inv(k):
        x = Decimal(1)/k
        total = Decimal(0)
        power = x
        for j in range(100):
            total += power/(2*j+1)
            power *= -x*x
        return total

    with localcontext() as ctx:
        ctx.prec = 100
        pi = 16*atan_inv(5)-4*atan_inv(239)
        total = sum(Decimal(factorial(4*i)*factorial(3*i)*(252*i*i+63*i+5)) /
                    (factorial(i)**7*(-24**4)**i) for i in range(80))
        error = abs(total*pi*pi/48-1)
        assert error < Decimal("1e-90")
        print(f"80 terms, 100-digit working precision, relative error {error:.2E}")


if __name__ == "__main__":
    U, delta = vector_fields()
    R = divisibility(U, delta)
    a, d = projection(R)
    tables(R, U, delta)
    summation(a, d)
    numerical_check()
