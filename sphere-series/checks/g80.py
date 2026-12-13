#!/usr/bin/env python3
"""Exact polynomial checks for the negative sextic series at -1/80**3.

Run from the repository root with python checks/g80.py.
The proof in the manuscript handles orientations, convergence and Stokes' theorem.
"""
from itertools import combinations, permutations
from math import prod

from flint import fmpq, fmpq_mpoly_ctx, fmpq_poly

if not __debug__:
    raise SystemExit("Use ordinary Python without -O or -OO to enable assertions.")


def verify_jacobian():
    # Treat s as an indeterminate and preserve the order of all six real coordinates.
    names = tuple("c1 c2 c3 c4 c5 t1 t2 t3 t4 t5 s r".split())
    ring = fmpq_mpoly_ctx.get(names)
    z = list(ring.gens())
    c, t, s, r = z[:5], z[5:10], z[10], z[11]
    F = [x+(s-1)*sum(t[:4])/4 for x in t[:4]] + [1+sum(c), sum(t)]
    rows = [[x] + [c[j]*x.derivative(5+j)-t[j]*x.derivative(j)
                   for j in range(5)] for x in F]
    D = ring.constant(0)
    for p in permutations(range(6)):
        inversions = sum(p[i] > p[j] for i, j in combinations(range(6), 2))
        D += (-1)**inversions * prod(row[j] for row, j in zip(rows, p))
    cof = [prod(c[:j]+c[j+1:]) for j in range(5)]
    assert D == s*((1+sum(c))*prod(c)+sum(x*x*v for x, v in zip(t, cof)))
    assert D - s*sum((x*x+y*y-r*r)*v for x,y,v in zip(c,t,cof)) == (
        s*(prod(c)+r*r*sum(cof)))
    radius = fmpq(2, 9)
    assert 3*radius < 1 < 5*radius
    assert D(*([-radius]*5+[0]*5+[1, radius])) == (1-5*radius)*(-radius)**5 > 0
    print("Checked the real Jacobian and its sign at the unique preimage.")


def verify_scalar():
    ring = fmpq_mpoly_ctx.get(("w1", "w2", "w3", "w4", "w5", "w6"))
    w = list(ring.gens())
    q = w[:5] + [-sum(w[:5])]
    h = sum(w)
    base = 2880

    def H(x):
        return sum(t**3 for t in x)**2 + base*prod(x)

    # Independent coordinates q1,...,q5 with q6 = -(q1+...+q5).
    a, b, c, d, e = (sum(prod(v) for v in combinations(q, j))
                     for j in range(2, 7))
    p = H(q)
    assert p == 9*b*b + base*e
    g = (H(w)-p)/h
    assert h*g == H(w)-p

    # The explicit homogeneous tangent field.
    def L(j):
        mean = sum(t**j for t in q)/6
        return [t**j-mean for t in q]

    U = [(-4*a*a*b-96*a*d+52*b*c)*l1 + (960*e-87*b*b)*l2
         + (64*a*b-128*d)*l3 + 72*b*l5
         for l1, l2, l3, l5 in zip(L(1), L(2), L(3), L(5))]

    def directional(v, f):
        return sum(t*f.derivative(i) for i, t in enumerate(v))

    def divergence(v):
        return sum(v[i].derivative(i) for i in range(5))

    assert sum(U) == 0 and divergence(U) == 0 and directional(U, p) == 0
    print("Checked the vanishing of div(U) and U(H(q)).")

    # Work on the slice q6=1, using w1,...,w4 as y1,...,y4.
    y = w[:4]+[-sum(w[:4])]
    z = [v - fmpq(1, 5) for v in y] + [ring.constant(1)]

    def jet(f, order):
        return ring.from_dict({k: a for k, a in f.to_dict().items()
                               if sum(k) <= order})

    A = fmpq(207360, 5**8)
    B = fmpq(6480, 5**4)
    assert jet(H(z), 2) == B*sum(v*v for v in y)
    assert jet(U[5].compose(*z), 0) == -A
    for j in range(4):
        vi = U[j].compose(*z) - z[j]*U[5].compose(*z)
        assert jet(vi, 1) == 3*A*y[j]
    assert 3*A/B**2 == fmpq(2, 135)
    r = fmpq(2, 9)
    assert (1+5*r**3)**2 < base*r**5
    assert 9*r**2 < fmpq(24,25)*fmpq(5,2)
    print("Checked both local expansions and the radius inequalities.")

    J = -directional(U, g)
    assert h*J == -directional(U, H(w))

    # Group monomials whose exponents all agree modulo three.
    C = {}
    for powers, coeff in J.to_dict().items():
        assert sum(powers) == 12
        r = powers[0] % 3
        if any(j % 3 != r for j in powers):
            continue
        mu = tuple(sorted([j//3 for j in powers if j >= 3], reverse=True))
        assert sum(mu) == 4-2*r
        C[r, mu] = C.get((r, mu), 0) + coeff
    C = {key: value for key, value in C.items() if value}
    table = {key: value/6 for key, value in C.items()}
    print("l   mu                 C_(l,mu)/6")
    for r, mu in sorted(table):
        print(f"{r}   {str(mu):19}  {table[r, mu]}")
    assert table == {(0, (3, 1)): 180, (0, (2, 2)): 180,
                     (0, (2, 1, 1)): -900, (0, (1, 1, 1, 1)): -1620,
                     (1, (2,)): -4500, (1, (1, 1)): -252900,
                     (2, ()): 167040}

    def fall(x, j):
        return prod(x-i for i in range(j))

    # Work in Q[n] so that this test covers every n >= 1.
    n = fmpq_poly([0, 1])
    A = [sum(c*prod(fall(n, j) for j in mu)
             for (v, mu), c in C.items() if v == r) for r in range(3)]
    assert A == [-3240*n*n*(4*n*n-1), -5400*n*(286*n-5), 1002240]
    L = 5418*n*n + 693*n + 29
    # Multiply through by the falling factorial of 6n of order four.
    lhs = sum((-1)**r*A[r]*fall(3*n+r, 2)*fall(6*n-(4-2*r), 2*r)
              / (2*base**(r+1)) for r in range(3))
    assert lhs == fmpq(1, 691200)*L*fall(6*n, 4)
    assert A[2]/base**3 == fmpq(29, 691200)  # At n=0 only residue 2 remains.
    print("Checked the polynomial weight and the separate n=0 contribution.")


if __name__ == "__main__":
    verify_jacobian()
    verify_scalar()
