"""Chow V. Exact Laurent calculation, coefficient extraction and degree bounds.

The manuscript explains why the five-angle integral equals 3/32 times
the four-angle average. Run with Python 3.10+, standard library only.
"""
from fractions import Fraction as Fr
from math import comb, factorial, lcm, prod

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")


class Poly(dict):
    """Integer Laurent polynomials in a,b,z,w with exponent tuples as keys."""
    def __init__(self, data=0):
        if isinstance(data, int):
            data = {(0, 0, 0, 0): data}
        super().__init__((m, c) for m, c in data.items() if c)

    def __add__(self, other):
        out = self.copy()
        for m, c in Poly(other).items():
            out[m] = out.get(m, 0) + c
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        other = Poly(other)
        out = {}
        for (i, j, r, s), x in self.items():
            for (k, l, u, v), y in other.items():
                m = (i + k, j + l, r + u, s + v)
                out[m] = out.get(m, 0) + x*y
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n < 0:
            (m, c), = self.items()
            assert c == 1
            return Poly({tuple(n*j for j in m): 1})
        return prod([self]*n, start=Poly(1))

    def divide_exactly(self, k):
        assert all(c % k == 0 for c in self.values())
        return Poly({m: c // k for m, c in self.items()})

    def euler(self, i):
        return Poly({m: c*m[i] for m, c in self.items()})


def jacobian(columns):
    # After j columns, minors[mask] uses the rows in mask in increasing order.
    # Append a column by Laplace expansion along it.
    minors = {0: Poly(1)}
    for f in columns:
        new = {}
        for i, entry in enumerate([f] + [f.euler(k) for k in range(4)]):
            for mask, minor in minors.items():
                if mask & (1 << i):
                    continue
                key = mask | (1 << i)
                swaps = (mask >> (i+1)).bit_count()
                new[key] = new.get(key, Poly()) + (-1)**swaps * minor * entry
        minors = new
    return minors[31]


a, b, z, w = [Poly({m: 1}) for m in (
    (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))]


def f(x):
    return (x**3-1)*(x**2+1)


def g(x):
    return (x+1)*(x**4-x**2+1)


def k(x):
    return x**2-x+1


def check_laurent():
    assert f(z)*g(z)*k(z) == z**12-1
    R = -(z**6-z**-6)*(w**6-w**-6)
    L = z-w
    U = -f(z)*g(w)*(z*w)**-2
    V = g(z)*f(w)*(z*w)**-2
    K = k(z)*k(w)*(z*w)**-2
    C = L**2*K
    q2 = 2*((z-z**-1)*(w-w**-1)-z-z**-1-w-w**-1)-1  # 2Q
    D = (33-q2**2).divide_exactly(4)-C
    assert L*D == U+V
    assert K*U*V == R
    X, Y = a+b-D, L*a-U
    M, N = C*b**-1-1, K*(V-L*a)*(a*b)**-1
    assert q2**2+4*(X*M+Y*N) == 33-4*(a+b+R*(a*b)**-1)
    cols = [X, Y, q2, M, N]
    print("Column sizes (X,Y,2Q,M,N):", [len(p) for p in cols])
    D0 = jacobian(cols)  # 2 times the determinant, some entries are odd
    assert len(D0) == 1450
    filtered = Poly({m: v for m, v in D0.items()
                     if m[2] % 6 == m[3] % 6 == (m[2]-m[3]) % 12 == 0}).divide_exactly(2)
    assert filtered == (24*R*(a*b)**-1 + (168-12*a)*b**-1
                        + 3*((z*w**-1)**6+(w*z**-1)**6)*b**-1
                        + 36*((w*z**-1)**6-(z*w**-1)**6)*b**-2)
    print("Full determinant:", len(D0), "terms. Filtered terms:", len(filtered))
    for m, c in sorted(filtered.items()):
        print("  ", m, c)

    # Average each frequency over the two reflections z^6 -> -z^(-6)
    # and w^6 -> -w^(-6), independently.
    total = Poly()
    for (i, j, r, s), c in filtered.items():
        for u in (0, 1):
            for v in (0, 1):
                key = (i, j, (-1)**u*r, (-1)**v*s)
                sign = (-1)**((u*r//6 + v*s//6) % 2)
                total += Poly({key: sign*c})
    assert total == 4*(24*R*(a*b)**-1 + (168-12*a)*b**-1) + 6*R*b**-1
    print("Laurent identities, projection and reflections: OK")
    # The coefficient of z^6*w^(-6) in R is +1. Read off coefficients
    # of c, ac, 1/b, a/b after the four reflections have been averaged.
    return tuple(Fr(total[m], 4) for m in ((-1, -1, 6, -6), (0, -1, 6, -6),
                                           (0, -1, 0, 0), (1, -1, 0, 0)))


def P(n):
    return 534060*n**3+363222*n**2+51776*n+2240


def coeff(n):
    return Fr(factorial(12*n), 33**(6*n)*factorial(6*n)*factorial(2*n)*factorial(n)**4)


def check_weights(weights):
    h = Fr(33, 4)
    # After clearing (l+1) these are polynomials of degree at most three.
    for l in range(4):
        a1 = Fr(11, 2)*l*(6*l+1)
        ab = Fr(363, 4)*l**2
        ib = Fr(2, 33)*(2*l+1)*(6*l+1)*(6*l+5)
        aib = (2*l+1)*(6*l+1)*l
        assert 44*((l+1)*(24*a1+Fr(3, 2)*ab)+168*ib-12*aib) == P(Fr(l, 2))

    # Independent multinomial extraction at small n. Fix the common count
    # after inserting the numerator, including possible powers of c=R/(ab).
    def moment(n, i, j, k):
        l = 2*n
        orders = (l-i, l-j, l-k)
        if min(orders) < 0:
            return 0
        m = sum(orders)
        rising = prod(Fr(5, 2)+r for r in range(m))
        return rising*comb(l, n)**2/(h**m*prod(map(factorial, orders)))

    values = []
    terms = [(0, 0, 1), (1, 0, 1), (0, -1, 0), (1, -1, 0)]
    for n in range(10):
        exact = sum(w*moment(n, *t) for w, t in zip(weights, terms))
        values.append((2*n+1)*exact/coeff(n))

    # Recover the cubic by forward differences, before comparing it to P.
    # The all-n identity above supplies the degree bound independently.
    v0, v1, v2, v3 = values[:4]
    c3 = (v3 - 3*v2 + 3*v1 - v0)/6
    c2 = (v2 - 2*v1 + v0)/2 - 3*c3
    c1 = v1 - v0 - c2 - c3
    cubic = [c3, c2, c1, v0]
    den = lcm(*(c.denominator for c in cubic))
    nums = [int(c*den) for c in cubic]
    print("Recovered coefficients in descending powers of n:", nums, "/", den)
    # Chow's four coefficients have gcd 2. Restore his normalization.
    assert den == 22
    chow = [2*c for c in nums]
    print("In Chow's normalization:", chow, "/", 2*den)
    assert chow == [534060, 363222, 51776, 2240]
    assert all(2*den*v == P(n) for n, v in enumerate(values))
    # With the added fifth angle, S/average = 15972 sqrt(33).
    assert (Fr(32*44, 3))**2*h**5 == 15972**2*33
    assert Fr(32, 15972) == Fr(8, 3993)
    print("Polynomial identity, factorials and normalization: OK")

    # Use 3 < pi < 22/7, and 11/2 < sqrt(33) < 23/4.
    assert coeff(1)*P(1)/3 < 100
    assert 8*Fr(2**16, 11**6) < Fr(1, 3)
    assert 2240 + 100/(1-Fr(1, 3)) == 2390
    assert 7 < 8*9*2240/(3993*Fr(23, 4))
    assert 8*Fr(22, 7)**2*2390/(3993*Fr(11, 2)) < 9
    print("7 < degree(T^5 -> S^5) < 9, so degree = 8.")


if __name__ == "__main__":
    check_weights(check_laurent())
