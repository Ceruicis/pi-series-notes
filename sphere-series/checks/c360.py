"""Exact checks for Chow's series with constant 360. Requires SymPy."""
from itertools import product
from math import comb

import sympy as sy


if not __debug__:
    raise SystemExit("Run without -O or -OO to enable the algebra checks.")


def verify():
    # c, d are cos(theta), sin(theta). The pairs (p,u) and (q,v)
    # are twice the unit vectors at the angles alpha and beta.
    c, d, p, u, x, q, v, y = sy.symbols("c d p u x q v y")
    A, B, a, b, P, Q = 4*c**2, 4*d**2, x**2, y**2, p**2, q**2
    C, D, E = A*B, 4-P, 4-Q
    M, N = x*(p+x)*Q, a*y*(q+y)
    U, V = x*c*v, y*d*u
    f1, f2 = p/x-1, q/y-1
    g1 = A*(P-3) + M + (1+p/x)*U**2
    g2 = B*(Q-3) + N + (1+q/y)*V**2
    L = 12 + A*p*(P-3)/x + B*q*(Q-3)/y - a*b
    J = ((3*A*D+B*M)*(3*B*E+A*N)
         - A*B*(P*(Q-3)+N)*(Q*(P-3)+M))

    def check_zero(expr):
        """Reduce a polynomial modulo all three circle equations."""
        expr = sy.expand(expr)
        for z, z2 in [(u, D), (v, E), (d, 1-c**2)]:
            expr = sy.rem(expr, z**2-z2, z)
        assert sy.expand(expr) == 0

    check_zero(x*y*(f1*g1+f2*g2+U**2+V**2-L))

    # Differentiate before imposing the circle equations. The factors
    # of i from xi and eta are omitted, giving one overall minus sign.
    def rotation(t, w):
        return lambda h: t*h.diff(w) - w*h.diff(t)

    derivatives = [rotation(p, u), lambda h: x*h.diff(x),
                   rotation(q, v), lambda h: y*h.diff(y), rotation(c, d)]
    z = [f1, f2, g1, g2, U, V]
    rows = [[0, 0, 2*g1, 2*g2, U, V]] + [[op(h) for h in z] for op in derivatives]
    matrix = sy.Matrix(rows)*sy.diag(x, y, 1, 1, 1, 1)
    matrix = matrix.applyfunc(sy.expand)
    check_zero(matrix.det(method="domain-ge") + 4*x*y*J)
    print("Chow 360: product splitting and signed angular determinant verified.")

    # Use the tangent chart (Re F1, Im F1, Re F2, Im F2, arg F3),
    # with F1 and F2 normalized. Each of the five rows needs 1/sqrt(3).
    h = U + sy.I*V
    tangent_rows = []
    for i, op in enumerate(derivatives):
        factor = sy.I if i in (1, 3) else sy.Integer(1)
        tangent_rows.append([factor*op(component) for component in (f1, f2, h)])
    degree = 0
    for sx, syy, su, sv in product((-1, 1), repeat=4):
        values = {x: sx, p: sx, y: syy, q: syy, u: su*sy.sqrt(3),
                  v: sv*sy.sqrt(3), c: sx*sv, d: 0}
        assert h.subs(values) == sy.sqrt(3)
        assert f1.subs(values) == f2.subs(values) == 0
        mat = []
        for row in tangent_rows:
            m, n, t = (entry.subs(values) for entry in row)
            mat.append([sy.re(m), sy.im(m), sy.re(n), sy.im(n), sy.im(t)])
        jac = (sy.Matrix(mat)/sy.sqrt(3)).det()
        assert jac == sy.Rational(1, 3)
        degree += sy.sign(jac)
    assert degree == 16
    print("Chow 360: all sixteen signed Jacobians equal 1/3.")

    # For degrees up to four, projection keeps only frequencies 0 and +/-3.
    p3, q3 = sy.symbols("p3 q3")

    def moment(k, third):
        return sum(comb(k, j)*(third if k-2*j else 1)
                   for j in range(k//2+1) if (k-2*j) % 3 == 0)

    terms = sy.Poly(J, p, q).terms()
    assert max(max(powers) for powers, coeff in terms) == 4
    avg = sum(coeff*moment(j, p3)*moment(k, q3) for (j, k), coeff in terms)
    check_zero(avg - (36*C + 6*B**2*a + 4*A*(A+2)*a*b + C*a*y*q3))
    check_zero(2*(A*(A+2)+B*(B+2)) - (48-4*C))

    # The four inner angles retain precisely the diagonal in Z^5.
    exponents = sy.Matrix([[3, -3, 0, 0, 0], [-1, -1, 0, 0, 2],
                           [0, 0, 3, -3, 0], [0, 0, -1, -1, 2]])
    assert exponents.nullspace() == [sy.ones(5, 1)]

    n = sy.symbols("n")
    m0, m1, m2, m3 = (5*n+1)*(5*n+2), 12*n*(5*n+1), 144*n**2, 1728*n**2/5
    nu = (4*n+2)*(4*n+1)/(2*n+1)**2
    weight = sy.Rational(720, 2*12**3)*(36*nu*m0+(48-4*nu)*m1-4*m2+6*m3)
    assert sy.cancel(weight*(2*n+1)-(2924*n**3+2247*n**2+445*n+30)) == 0
    assert weight.subs(n, 0) == sy.Rational(720*36*2, 12**3) == 30
    print("Chow 360: cubic projection, diagonal and termwise weight verified.")


if __name__ == "__main__":
    verify()
