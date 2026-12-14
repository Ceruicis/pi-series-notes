"""Search for the square in Chow V with the height h unknown.

Let x=2*cos(u), y=2*cos(v), sigma=4*sin(u)*sin(v).
With the notation of the search note in sphere-series/README.md, solve
G+h=(alpha*sigma+beta*x*y+e*(x+y)+f)^2 for rational coefficients.
The search is restricted to the indicated monic factors of degrees
at most 2,2,1. Its output does not enter the proof.
Python 3.10+, standard library only. Coefficients in ascending order.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O to enable assertions.")

# The quadratic factors have discriminants 5,8,12.
FACTORS = {
    1: (),
    2: ((0, 1),),
    3: ((-1, 1), (1, 1)),
    4: ((0, 1), (-2, 0, 1)),
    5: ((-1, 1, 1), (-1, -1, 1)),
    6: ((0, 1), (-1, 1), (1, 1), (-3, 0, 1)),
}


def times(p, q):
    out = [0] * (len(p)+len(q)-1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            out[i+j] += u*v
    return tuple(out)


def evaluate(p, x, deriv=False):
    if deriv:
        return sum(i*c*x**(i-1) for i, c in enumerate(p) if i)
    return sum(c*x**i for i, c in enumerate(p))


def allocations(m):
    for bins in product(range(3), repeat=len(FACTORS[m])):
        p = [(1,), (1,), (1,)]
        for i, factor in zip(bins, FACTORS[m]):
            p[i] = times(p[i], factor)
        if all(len(poly)-1 <= bound for poly, bound in zip(p, (2, 2, 1))):
            yield tuple(p)


def values(polys, x, y):
    # Evaluate G=-A-B-C as G0(x,y)+sigma G1(x,y).
    p, r, hpoly = polys
    px, rx = evaluate(p, x), evaluate(r, x)
    a, b = px*evaluate(r, y), rx*evaluate(p, y)
    if x == y:  # Polynomial extension of the divided difference.
        u = px*evaluate(r, x, True)-rx*evaluate(p, x, True)
    else:
        u = F(a-b, y-x)
    v = evaluate(hpoly, x)*evaluate(hpoly, y)
    return a+b + F((4-x*y)*(u+v), 2), F(u-v, 2)


def coefficients(polys):
    # Extract coefficients of 1,x,x^2 from values at -1,0,1.
    T = ((0, 1, 0), (F(-1, 2), 0, F(1, 2)), (F(1, 2), -1, F(1, 2)))
    pts = list(product(range(3), repeat=2))
    grid = {(i, j): values(polys, i-1, j-1) for i, j in pts}
    return [{(r, s): sum(T[r][i]*T[s][j]*grid[i, j][k] for i, j in pts)
             for r, s in pts} for k in (0, 1)]


def roots(t):
    if t < 0:
        return ()
    t = F(t)
    q = F(isqrt(t.numerator), isqrt(t.denominator))
    if q*q != t:
        return ()
    return (q, -q) if q else (q,)


def solve(polys):
    """Find Q = alpha*sigma + beta*xy + e*(x+y) + f, up to sign."""
    g0, g1 = coefficients(polys)
    # [x^2 y^2]G0 = alpha^2 + beta^2, [xy]G1 = 2 alpha beta.
    top, mix = g0[2, 2], g1[1, 1]
    for plus, minus in product(roots(top+mix), roots(top-mix)):
        alpha, beta = (plus+minus)/2, (plus-minus)/2
        if alpha:
            pairs = [(g1[1, 0]/(2*alpha), g1[0, 0]/(2*alpha))]
        elif beta:
            e = g0[2, 1]/(2*beta)
            pairs = [(e, (g0[1, 1]-2*e**2)/(2*beta))]
        else:
            # Constant Q would make G constant as well.
            if not any(g1.values()) and not any(c for ij, c in g0.items() if ij != (0, 0)):
                raise ValueError("constant G: treat separately")
            pairs = [(e, g0[1, 0]/(2*e)) for e in roots(g0[2, 0]) if e]
        for e, f in pairs:
            q = (alpha, beta, e, f)
            if next(c for c in q if c) < 0:
                continue
            h = 16*alpha**2 + f**2 - g0[0, 0]
            # Identity test in the basis 1,sigma with sigma^2=(4-x^2)(4-y^2).
            # The two components have bidegree at most (2,2) on both sides.
            for x, y in product((-1, 0, 1), repeat=2):
                k = beta*x*y + e*(x+y) + f
                sq = alpha**2*(4-x*x)*(4-y*y) + k**2 - h, 2*alpha*k
                if sq != values(polys, x, y):
                    break
            else:
                yield h, q


def display(p):
    parts = []
    for i in reversed(range(len(p))):
        c = p[i]
        if c:
            parts.append(("+" if c > 0 else "-") +
                         (str(abs(c)) if i == 0 or abs(c) > 1 else "") +
                         ("", "x", "x^2")[i])
    return "".join(parts).lstrip("+")


def main():
    total, accepted = 0, 0
    before, current = (0,), (1,)
    for m in FACTORS:
        # Check the input using D_(m+1) = x D_m - D_(m-1).
        expansion = (1,)
        for factor in FACTORS[m]:
            expansion = times(expansion, factor)
        assert expansion == current
        before, current = current, tuple(x-y for x, y in
            zip((0,)+current, before+(0,)*(len(current)+1-len(before))))
        forms = list(allocations(m))
        total += len(forms)
        print(f"m={m}: {len(forms)} allocations")
        for polys in forms:
            for height, q in solve(polys):
                p, r, hpoly = map(display, polys)
                print(f"  P={p}, R={r}, H={hpoly}, "
                      f"Q=({', '.join(map(str, q))}), h={height}")
                accepted += int(height > 6)
    print(f"{total} allocations. {accepted} squares with h>6 (up to sign of Q).")


if __name__ == "__main__":
    main()
