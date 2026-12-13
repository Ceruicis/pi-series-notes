"""Check the determinant and coefficient identities in the 1/2401 proof.

Requires python-flint (tested with 0.9.0). All computations are exact.
"""

from collections import defaultdict
from functools import lru_cache

from flint import fmpq_mpoly_ctx


def check():
    # Work over Q with inverse variables ai, bi, zi for a, b, z.
    # Put u = (t+1) z r, so that u^2 = t^2-1 and d = sqrt(2).
    ctx = fmpq_mpoly_ctx.get(("a", "b", "z", "ai", "bi", "zi", "d", "h", "u", "t"))
    a, b, z, ai, bi, zi, d, h, u, t = ctx.gens()
    relations = (a*ai-1, b*bi-1, z*zi-1, d*d-2, h*h-7-t*t, u*u-t*t+1)

    def reduce_poly(v):
        # The leading monomials are pairwise coprime in lexicographic order.
        for g in relations:
            v = v % g
        return v

    def T(w):
        return 8*w**4 - 8*w*w + 1

    m = t+1
    x, y, i_sin = (a+ai)/2, (b+bi)/2, (a-ai)/2
    A, B = (m*z-h)*d/4, (h-(t-1)*zi)*d/4
    q = h-t*(z+zi)/2
    P = 1+t*(zi**2*T(x)-z**2*T(y))/14
    Q2 = (1+t*t)*q**2/7
    assert reduce_poly(m*(1-B*B)-(t-1)*zi**2*(1-A*A)) == 0
    assert reduce_poly(1+t*(zi**2*T(A)-z**2*T(B))/14-Q2) == 0

    # These five polynomials are X, mY, sqrt(7) Q/s, mM, mN
    # where s = t sqrt(1+t^(-2)).
    X = x-A
    Ym = m*(b-B)-u*zi*i_sin
    H = 4*t*zi**2*(x+A)*(x*x+A*A-1)/7
    K = -4*t*z**2*(y+B)*(y*y+B*B-1)/7
    Mm = m*H+(t-1)*zi**2*(x+A)*bi*K/2
    Nm = (m*(1-B*bi)+u*zi*i_sin*bi)*K/2
    assert reduce_poly(m**2*(P-Q2)-m*X*Mm-Ym*Nm) == 0
    v = tuple(map(reduce_poly, (X, Ym, q, Mm, Nm)))
    common = (t*t+7)*(t*t-1)*(t*t+1)

    def theta(c, j):
        # Clear denominators in t d/dt. Correct for the column scalings
        # since the original components must be differentiated first.
        out = common*t*c.derivative(9) + t*t*h*(t*t-1)*(t*t+1)*c.derivative(7)
        out += t*t*u*(t*t+7)*(t*t+1)*c.derivative(8)
        if j in (1, 3, 4):
            out -= t*(t-1)*(t*t+7)*(t*t+1)*c
        if j == 2:
            out += t*t*(t*t+7)*(t*t-1)*c
        return reduce_poly(out)

    def angular(k):
        w, wi = ctx.gens()[k], ctx.gens()[k+3]
        return [w*c.derivative(k)-wi*c.derivative(k+3) for c in v]

    # The four omitted factors of i have product 1.
    rows = [v, angular(0), [theta(c, j) for j, c in enumerate(v)],
            angular(1), angular(2)]

    @lru_cache(None)
    def determinant(cols):
        if not cols:
            return ctx.constant(1)
        row = rows[5-len(cols)]
        value = ctx.constant(0)
        for k, j in enumerate(cols):
            if row[j]:
                value += (-1)**k*row[j]*determinant(cols[:k]+cols[k+1:])
        return reduce_poly(value)

    # The numerator and denominator of 14 sqrt(7) D / psi,
    # using psi = t^2/(s u) on this circle.
    numer = reduce_poly(14*(t*t+1)*u*determinant(tuple(range(5))))
    denom = common*t*t*m**3
    groups = defaultdict(dict)
    for monom, coeff in numer.to_dict().items():
        j, k, ell = [monom[i]-monom[i+3] for i in range(3)]
        if j % 4 or k % 4 or (2*ell-j+k) % 8:
            continue
        key = (0,)*6 + monom[6:]
        assert key not in groups[j, k, ell]
        groups[j, k, ell][key] = coeff
    groups = {ex: ctx.from_dict(poly) for ex, poly in groups.items()}
    signs = (-1, 1)
    assert set(groups) == (
        {(0, 0, 0), (0, 0, -4)}
        | {(4*i, 0, -2) for i in signs} | {(0, 4*i, 2) for i in signs}
        | {(4*i, 4*j, 0) for i in signs for j in signs}
    )
    assert groups[0, 0, -4] == -denom*t*(t-1)**3/14
    raw = [
        groups[0, 0, 0],
        28*sum(groups[0, 4*i, 2]-groups[4*i, 0, -2] for i in signs),
        784*(groups[0, 0, -4]-sum(groups[4*i, 4*j, 0] for i in signs for j in signs))
    ]
    # Compare with the displayed R_j after multiplying by t(t+1).
    scaled = [
        t*t*(35*t**5-49*t**4+84*t**3-54*t*t-187*t+147)/14,
        -7*t**7+8*t**6-9*t**5-8*t**4-29*t**3+133*t-56,
        112*(t**3+3*t*t-t+1)
    ]
    table = [(8, -6, -8), (45, 15, 144), (224, 0, -448)]
    for j, (constant, fourth, pole) in enumerate(table):
        assert t*m*raw[j] == denom*t**j*scaled[j]
        # (1-t^4) R_j is a Laurent polynomial whose least exponent
        # is at least -1. Multiply by t before filtering powers.
        shifted = scaled[j]*(1-t)*(1+t*t)
        projection = ctx.from_dict({e: c for e, c in shifted.to_dict().items()
                                    if e[-1] % 4 == 1})
        assert projection == t*((constant+fourth*t**4)*(1-t**4)+pole)

    # Reuse the indeterminate t for the formal series index n.
    n = t
    weights = [(8*n+1)*(8*n+3), 2*n*(8*n+1), 4*n*n]
    total = sum(w*((2*n+2)*(u0-2*n*u2)+(2*n+1)*u1)
                for w, (u0, u1, u2) in zip(weights, table))
    assert total == (2*n+2)*(1920*n*n+304*n+15)
    print("1/2401: square, splitting, determinant, Fourier projection and weight verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are active.")
    check()
