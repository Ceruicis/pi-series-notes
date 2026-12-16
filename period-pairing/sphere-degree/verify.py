#!/usr/bin/env python3
"""Verify the finite algebra in N08 and N09, then enclose both series directly.

Run python3 verify.py with SymPy installed. No input data, network
access or floating-point tolerances are needed. The proof of the degree
formula and the analytic steps are in the accompanying note.
"""
from fractions import Fraction
from math import factorial, isqrt

import sympy as sp

if not __debug__:
    raise RuntimeError("Run without -O so that the checks are enabled.")

a, n, z = sp.symbols("a n z")
half = sp.S.Half
# Each entry gives the label, lambda, b_lambda and P_lambda(n).
CASES = (
    ("N08", sp.S.One, sp.Integer(199927),
     4043160*n**3 + 2748768*n**2 + 402864*n + 20160),
    ("N09", half, 28561*sp.sqrt(13),
     4043160*n**3 + 2564988*n**2 + 294126*n + 10395),
)

# Notation from the proof.
A = a**2 - 13
B = a*A**3
t = 108/B
T = (a-2)**3 - 3*(a-2)
Z = T**2-2
C = 1 - t*Z/2
H = sp.cancel((1 + t**2 - C**2)/(2*t))
W1, W2 = a**2-11*a+27, a**2-3*a-1
W = W1*W2
h2 = a*(a-4)
p = (a-7)*(a-5)*(a**2-6*a-1)/B
q = 27*(a-3)*(a-1)*T/B
M = 7*a**2 - 36*a + 35
m, mu = (M-6*z)/A, (M+6*z)/A
# Factoring off h avoids ever needing a second formal radical.
x0, y0 = p*z-q, p*z+q       # X/h and Y/h
c0 = 12*(a**2-7*a+13)/A**2  # c/h


def zero(expr):
    assert not sp.sympify(expr).has(sp.Float)
    assert sp.cancel(expr) == 0, expr


def reduce_z(expr):
    """Inputs are rational in a,n and polynomial in z after clearing factors."""
    top, bottom = sp.fraction(sp.together(expr))
    assert not bottom.has(z)
    return sp.rem(top, z**2-W, z)/bottom


def check_z(expr):
    zero(reduce_z(expr))


def derivative(v):
    return v.diff(a) + v.diff(z)*z*W.diff(a)/(2*W)


def d_times_h(v):
    """(h*v)'/h."""
    return derivative(v) + v*h2.diff(a)/(2*h2)


def geometry():
    X, Y, Xp, Yp, w, v = sp.symbols("X Y Xp Yp w v")
    # w=cos(gamma), v=sin(gamma). Compute the unnormalised triple product.
    J0 = sp.Matrix([[X-2*w, Y, 2*v], [Xp, Yp, 0], [2*v, 0, 2*w]]).det()
    zero(J0.subs(v**2, 1-w**2) - (2*w*(X*Yp-Y*Xp) - 4*Yp))
    zero(2*(1-t*w-C)/t - (Z-2*w))
    zero(1-2*t*w+t**2-C**2 - 2*t*(H-w))
    zero(T**2-4-a*(a-4)*(a-1)**2*(a-3)**2)
    zero(T-(a-2)*(a**2-4*a+1))
    zero(2*A**3*(H-1)-(a-4)**2*(a-3)**2*(a-1)**2*W1*(a**2-6*a-1)**2)
    zero(2*A**3*(H+1)-(a-7)**2*(a-5)**2*(a-2)**2*(a**2-4*a+1)**2*W2)
    assert sp.degree(sp.fraction(H)[0], a) == 12
    r, s, u = map(sp.sqrt, [13, 3, 10])
    left = [(3-r)/2, 3-u, 2-s, 1, 2, 3, (3+r)/2]
    right = [(11-r)/2, 2+s, 4, 5, 3+u, 7, (11+r)/2]
    for j, points in enumerate([left, right]):
        for i, v in enumerate(points):
            if i:
                assert v > points[i-1]
            assert sp.simplify(H.subs(a, v) - (-1)**(i+j+1)) == 0
    assert -sp.sqrt(5) < left[0] and -r < left[0] and left[-1] < r < right[0]
    assert 2 < sp.sqrt(5) < 3 and 4 < sp.sqrt(21) < 5
    for i, v in enumerate([sp.sqrt(5), sp.sqrt(21)]):
        assert W.subs(a, v) < 0 and (-1)**i*C.subs(a, v) > 0
        assert (-1)**i*H.diff(a).subs(a, v) > 0 and abs(H.subs(a, v)) < 1
        assert abs(t.subs(a, v)) < sp.Rational(1, 10)
    # The two interiors cut the real axis in the indicated open intervals.
    zeros = [0, 4, 1, 1, 3, 3]
    poles = [2, 2, 2-s, 2-s, 2+s, 2+s]

    def count(roots, eps):
        return sum(1 for root in roots if sp.sqrt(5) < eps*root < sp.sqrt(21))

    for eps, expected in [(1, 1), (-1, 0)]:
        assert count(zeros, eps) - count(poles, eps) == expected
    print("Jacobian, equatorial winding counts, interlacing and signs OK")


def pairing():
    R, S = 1-h2*x0**2, 1-h2*y0**2
    check_z(h2*x0*y0-C)
    check_z(R*S-t**2)
    check_z(R+S-2*t*H)
    check_z(R-S-4*h2*p*q*z)
    check_z(m*mu-13)
    check_z(2*h2*z*d_times_h(x0)-A*m*R)
    check_z(2*h2*z*d_times_h(y0)-A*mu*S)
    check_z(2*z*derivative(m)+c0*A*m)
    check_z(2*z*derivative(mu)-c0*A*mu)
    check_z(9*d_times_h(c0)-2*(mu*d_times_h(y0)-m*d_times_h(x0)))
    print("Period pairing: curve and all five differential relations OK")


def differential():
    u, X, Y, Xp, Yp, m0, mu0 = sp.symbols("u X Y Xp Yp m0 mu0")
    R, S = 1-X**2, 1-Y**2
    r, s = u*R, S/u
    ell, k = -2*X*Xp/R, -2*Y*Yp/S
    br, bs = -2*m0*X*Y, 2*mu0*Y**2

    def delta(v, base):
        return u/(u-1)*(v/(1-v)-base/(1-base))

    zero(ell*br*delta(r, R) - 4*Y*m0*Xp/R*r/(1-r))
    zero(k*bs*delta(s, S) - 4*Y*mu0*Yp/(1-s))
    j = sp.symbols("j")
    zero((j+sp.Rational(5, 6))*(j+sp.Rational(2, 3))
         - (j**2+3*j/2+sp.Rational(5, 9)))
    # Consecutive coefficient ratios after gamma averaging, without B^(-2n).
    zero(108**2*(n+sp.Rational(1, 6))*(n+sp.Rational(1, 3))
         *(n+sp.Rational(5, 6))*(n+sp.Rational(2, 3))/(n+1)**4
         - sp.rf(6*n+1, 6)/(sp.rf(2*n+1, 2)*(n+1)**4))
    print("Pole cancellation and diagonal factor OK")


def catalogue():
    """Compare the two Pochhammer quotients in formulas.md at all n."""
    rho = sp.Rational(7**7, 4*13**7)
    upper = {
        "N08": [sp.Rational(j, 7) for j in range(1, 7)],
        "N09": [sp.Rational(j, 14) for j in (1, 3, 5, 9, 11, 13)],
    }
    for label, lam, _, _ in CASES:
        # Both unweighted terms start at 1. Their successive ratios agree.
        from_list = rho*sp.prod(n+a for a in upper[label])/(
            (n+1)**5*(n+sp.Rational(3, 2)))
        from_paper = sp.rf(7*n+lam, 7)/(
            13**7*(n+lam)*(2*n+2)*(2*n+3)*(n+1)**4)
        zero(from_list - from_paper)
    print("Pochhammer parameters in the formula list OK")


def weights():
    U = sp.cancel(B*y0)
    G = (n+sp.Rational(5, 6))*(n+sp.Rational(2, 3))
    F = U*((M-6*z)**2*B**2*n**2 + (M+6*z)**2*(B**2-h2*U**2)*G)
    linear = sp.Poly(reduce_z(F), z).nth(1)
    Q = sp.Poly(sp.cancel(4*linear/(A*B)), a)
    assert Q.degree() == 13 and Q.nth(13) == 340*n**2
    assert all(sp.degree(v, n) <= 2 for v in Q.all_coeffs())
    for label, lam, b, P in CASES:
        const = sp.Rational(507, 7) if lam == 1 else sp.Integer(39)
        zero(3*13**(5+lam)/b-const)
        total = 0
        for j in range(int(2*lam-1), 14, 2):
            ell = lam + (j-3)*half
            term = sp.cancel((2*n+1)*13**ell*Q.nth(j)
                             *sp.rf(n+lam-ell, ell)*sp.rf(7*n+lam, 5-ell))
            assert sp.degree(term, n) <= 8
            # In particular j=13 at n=0 must be checked before dividing by 7n.
            zero(term.subs(n, 0) - 13**ell*Q.nth(j).subs(n, 0)*sp.rf((3-j)*half, 5))
            total += term
        zero(total-const*sp.rf(6*n+1, 5)*P)
        print(f"{label}: cubic weight identity, including n=0, OK")


def north():
    # Reflection interchanges the arguments, swaps m and mu, and multiplies
    # c by -eta. Only eta=1 contributes to the odd part.
    U, V, Up, Vp, m0, mu0, c = sp.symbols("U V Up Vp m0 mu0 c")
    for eta in (1, -1):
        L = eta*m0*Up*V - mu0*U*Vp + eta*c*U*V
        reflected = eta*mu0*Vp*U - m0*V*Up + eta*(-eta*c)*V*U
        zero(reflected+eta*L)
    r, s, i = sp.sqrt(13), sp.sqrt(3), sp.I
    assert t.subs(a, sp.sqrt(5)) < 0 and q.subs(a, sp.sqrt(5)) < 0
    phase = (7+i*s)/(2*r)
    zero(phase**3-(35+18*i*s)/(13*r))
    z0 = -i*sp.sqrt(-W.subs(a, 0))
    zero(m.subs({a: 0, z: z0})+r*phase**3)
    X0 = 2*(-i*sp.cancel(a*q).subs(a, 0) +
            sp.cancel(a*p).subs(a, 0)*sp.sqrt(-W.subs(a, 0)))
    zero(X0-2*(105*s-162*i)/13**3)
    assert sp.simplify(X0*phase**3).is_positive
    zero(sp.simplify(sp.im(-r*(1/phase+2*phase)))+s/2)
    print("Reflection, north branch, phase and limiting coefficient OK")


def atan_bounds(q, terms=64):
    """Bound arctan(1/q) by adjacent partial sums of its alternating series."""
    assert q > 1 and terms > 0 and terms % 2 == 0
    lo = sum(Fraction((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(terms))
    return lo, lo + Fraction(1, (2*terms+1)*q**(2*terms+1))


def pi_bounds():
    """Machin's identity, with the subtracted interval reversed."""
    a_lo, a_hi = atan_bounds(5)
    b_lo, b_hi = atan_bounds(239)
    return 16*a_lo - 4*b_hi, 16*a_hi - 4*b_lo


def series_bounds(lam, P, terms=32):
    """Use factorials for the direct sum and a polynomial test for the tail."""
    # If u_n is the original summand, then u_(n+1)/u_n = num/den.
    # Positivity of every coefficient proves 0 < u_(n+1)/u_n < 1/200
    # simultaneously for all integers n >= 0.
    num = P.subs(n, n+1)*sp.rf(7*n+lam, 7)
    den = P*13**7*(n+lam)*(2*n+2)*(2*n+3)*(n+1)**4
    assert all(c > 0 for c in sp.Poly(num, n).all_coeffs())
    assert all(c > 0 for c in sp.Poly(den-200*num, n).all_coeffs())

    def term(k):
        # Evaluate (k+lambda)_(6k) independently of the coefficient extraction.
        if lam == 1:
            rising = Fraction(factorial(7*k), factorial(k))
        else:
            assert lam == half
            rising = Fraction(factorial(14*k)*factorial(k),
                              4**(6*k)*factorial(7*k)*factorial(2*k))
        weight = P.subs(n, k)
        assert weight.is_Integer
        return (int(weight)*rising
                / (factorial(2*k+1)*factorial(k)**4*13**(7*k)))

    partial = sum(term(k) for k in range(terms))
    return partial, partial + term(terms)*Fraction(200, 199)


def direct_check(places=60):
    """Certify common decimal prefixes. This test alone cannot prove equality."""
    pi_lo, pi_hi = pi_bounds()
    for label, lam, b, P in CASES:
        lo, hi = series_bounds(lam, P)
        # Both b^2 are integers. Integer square root gives bounds on b.
        scale = 10**(places+15)
        squared = b**2
        assert squared.is_Integer and b > 0
        root = isqrt(int(squared)*scale**2)
        rhs_lo = Fraction(root, scale)/pi_hi**2
        rhs_hi = Fraction(root+1, scale)/pi_lo**2
        assert max(lo, rhs_lo) < min(hi, rhs_hi), f"{label}: disjoint intervals"
        # The union lies in one decimal cell, with no reliance on rounding.
        factor = 10**places
        prefix = min(lo, rhs_lo)*factor // 1
        assert max(hi, rhs_hi)*factor < prefix+1
        whole, digits = divmod(prefix, factor)
        print(f"{label}: series and b/pi^2 agree through {places} decimal places")
        print(f"     {whole}.{digits:0{places}d}...")


if __name__ == "__main__":
    catalogue()
    geometry()
    pairing()
    differential()
    weights()
    north()
    direct_check()
