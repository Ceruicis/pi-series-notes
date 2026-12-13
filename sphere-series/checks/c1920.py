#!/usr/bin/env python3
"""Verify the polynomial identities and weight for Chow's 1920 series."""

from collections import defaultdict
from itertools import permutations
from math import prod

import sympy as sp


def determinant(rows, variables):
    """Evaluate a sparse determinant over the polynomial ring."""
    rows = [[sp.Poly(entry, *variables) for entry in row] for row in rows]
    value = 0
    for order in permutations(range(len(rows))):
        if any(rows[i][k].is_zero for i, k in enumerate(order)):
            continue
        inversions = sum(left > right for i, left in enumerate(order)
                         for right in order[i + 1:])
        value += (-1)**inversions * prod(row[j] for row, j in zip(rows, order))
    return value


def numerator():
    """Return the scaled determinant D for which J = -D / (4 x (pq)^2)."""
    variables = sp.symbols("a u b v s")
    a, u, b, v, s = variables
    p, q, x = a*b, u*v, s**2
    terms = ((s-1)*a**2/u, (s+1)/(a*u), (s-1)*b**2/v, (s+1)/(b*v),
             (x-1)*q**2/(x*p))
    F = (a+u-1, b+v-1, s*(1-p)-q)
    C = (s-1)*(1+p)*q + 2*s*(a+b+p-q)
    H = (v*C-(s-1)*(a*a+a+1)*b*v-2*s*a,
         (1-a)*C-(s-1)*(b*b+b+1)*a*u-2*s*b,
         (1-s**(-2))*q**2-(1-1/s)*p*q-2*p-(1+1/s)*q)
    assert sp.cancel(prod(terms)-(x-1)**3/x) == 0
    assert sp.cancel(p*q*(8-sum(terms))-sum(f*h for f, h in zip(F, H))) == 0

    # Replace G by H and clear the Laurent denominator x of H3.
    # The entry in the last row and column is x*s*dH3/ds.
    Z = F + H[:2] + (sp.expand(x*H[2]),)
    rows = [(0, 0, 0) + Z[3:]]
    rows += [tuple(sp.diff(k, j) for k in Z) for j in variables[:4]]
    rows.append(tuple(s*sp.diff(k, s) for k in Z[:-1])
                + (s*sp.diff(Z[-1], s)-2*Z[-1],))
    full = determinant(rows, variables)
    reduced = [rows[0]]
    reduced += [tuple(m-n for m, n in zip(rows[j], rows[j+1])) for j in (1, 3)]
    reduced += [rows[-1]]
    assert full == -determinant([row[2:] for row in reduced], variables)
    return full, s


def project(full, s):
    """Project the weighted determinant and remove repeated factors."""
    x = s**2
    product = (x-1)**3/x
    groups = defaultdict(int)
    for powers, c in full.terms():
        i, j, k, l, m = (e-2 for e in powers)
        if (i-j) % 3 or (k-l) % 3:
            continue
        r, t = (i-j)//3, (k-l)//3
        exponents = (r, -j-r, t, -l-t, 0)
        shift = min(exponents)
        label = tuple(sorted((e-shift for e in exponents), reverse=True))
        groups[label] += (-c/4)*s**m*(s-1)**(-r-t)*(s+1)**(j+r+l+t)*product**shift
    for label, f in groups.items():
        groups[label] = sp.cancel((f+f.subs(s, -s))/2)

    A = [(2*x+3)/2, x*(5-x)/(2*(x-1)), (5*x+2)/(2*(x-1)),
         (5*x+1)/(x-1)**2, x*(3-x)*(x+1)/(x-1)**3]
    B = {1: -x/(2*(x-1)), 3: -5*x/(4*(x-1)**2), 4: -x**2/(x-1)**3}
    for k, f in enumerate(A):
        assert sp.cancel(groups.pop((1,)*k + (0,)*(5-k))-f) == 0
    for k, f in B.items():
        assert sp.cancel(groups.pop((2,) + (1,)*(k-1) + (0,)*(5-k))-f) == 0
    assert all(v == 0 for v in groups.values())

    # The angular derivative gives (2-k)t1 T_k ~ (7-k)T_{k+1} - 8T_k.
    for k, f in B.items():
        A[k] -= 8*f/(2-k)
        A[(k+1) % 5] += (7-k)*f/(2-k)*(product if k == 4 else 1)
    z = sp.Symbol("x")
    reduced = [(5*z+3)/2, z*(13-z)/(2*(z-1)), (2-z)/(2*(z-1)),
               (1-5*z)/(z-1)**2, z*(2-z)/(z-1)**2]
    for new, old in zip(reduced, A):
        assert sp.cancel(new.subs(z, s**2)-old) == 0
    return reduced, z


def weights(reduced, x):
    """Check the rational identity in n for n >= 1, then check n = 0."""
    n = sp.Symbol("n")
    moments = [1, -n/(2*n+1), -sp.Rational(2, 3), 2*(2*n-1)/(3*(3*n-1))]
    basis = [1, x, 1/(x-1), 1/(x-1)**2]
    factorial_ratio = [(5*n+1)*(5*n+2), 5*n+1, 1, 1/(5*n), 1/(5*n*(5*n-1))]
    W = []
    for k, f in enumerate(reduced):
        y = sp.Symbol("y")
        expansion = sp.expand(f.subs(x, y+1))
        linear = expansion.coeff(y, 1)
        coeffs = [expansion.coeff(y, 0)-linear, linear,
                  expansion.coeff(y, -1), expansion.coeff(y, -2)]
        assert sp.cancel(sum(c*b for c, b in zip(coeffs, basis))-f) == 0
        moment = sum(c*v for c, v in zip(coeffs, moments))
        W.append(sp.factor(30*(8*n)**k*factorial_ratio[k]*moment))
    assert W[2] == -1600*n**2
    assert sp.cancel(W[3]+W[4]-2048*n**2) == 0
    poly = 6671*n**3+5278*n**2+1185*n+90
    assert sp.cancel((2*n+1)*sum(W)-poly) == 0
    assert 30720*reduced[0].subs(x, 0)/8**3 == poly.subs(n, 0)
    assert 30720*2 == 32*1920


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O or -OO to keep assertions enabled.")
    weights(*project(*numerator()))
    print("Chow 1920 passed the split, determinant, projection and weight checks.")
