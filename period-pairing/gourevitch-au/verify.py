"""Checks for Gourevitch's series and Au's identity. Python 3.9+, standard library."""
from fractions import Fraction as Q
from itertools import product
from math import gamma, pi, prod, fsum, isclose

H = Q(1, 2)


def check_equal(x, y):
    if x != y:
        raise ArithmeticError((x, y))


def weight(n, b, c, d):
    m = 2*n + d
    return ((3*m+1)*(7*m*m+4*m+1-2*d*d-4*(b*b+c*c))
            + (d*d-4*b*b)*(d*d-4*c*c)/(m+1))


def check_weight():
    # After multiplication by (m+1)*(beta-1), each variable has
    # degree at most 5. Six distinct values per variable suffice.
    for n, b, c, d in product(map(Q, range(6)), repeat=4):
        m = 2*n+d
        u, v = (b+c-d)/2, (b-c-d)/2
        beta = n+H-b
        X = (n+H+b)*((n+d+H)**2-c*c)
        Y = n*(n-u)*(n-v)
        moment = (8*Y-X)*m/(beta-1) - 4*Y + X*beta/(m+1)
        check_equal(16*moment, weight(n,b,c,d))
    for n in map(Q, range(5)):
        check_equal(4*n**3 - H*(n+H)**3, (2*n-1)*(28*n*n+8*n+1)/16)
        check_equal(weight(n,Q(0),Q(0),Q(0)), 168*n**3+76*n*n+14*n+1)


def check_operator():
    # R = theta(f_i)/f_i. Compute the first three normalized derivatives
    # by the product rule. All operations here use exact rational numbers.
    # After clearing (1-2t)^5 the degrees in i,u,v are at most three
    # and the degree in t is at most seven.
    for i,u,v in product(map(Q, range(4)), repeat=3):
        h = H+u+v
        for k in range(1,10):
            t = Q(k,21)
            y, r = 1-t, 1-2*t
            z = 4*t*y
            R = (2*i*y+(i+h)*t)/r
            # dR/dt = (3i+h)/r^2
            R1 = (3*i+h)*t*y/r**3
            R2 = (3*i+h)*t*y*(r*r+6*t*y)/r**5
            D2, D3 = R*R+R1, R**3+3*R*R1+R2
            a, b, c = h, H+u, H+v
            lhs = D3+2*(u+v)*D2+4*u*v*R
            lhs -= z*(D3+(a+b+c)*D2+(a*b+b*c+c*a)*R+a*b*c)
            A = -t*t/(4*y)
            rhs = 4*y*(2-t)/r*(i*(i+u)*(i+v)-A*(i+h)*((i+H)**2-(u-v)**2))
            check_equal(lhs, rhs)


def evaluate(b,c,d):
    """Sum the left side by a term ratio and form the gamma quotient."""
    S = (b,-b,c,-c)
    V = ((b+c)/2,-(b+c)/2,(b-c)/2,-(b-c)/2)
    K = 1.0
    terms = []
    for n in range(60):
        terms.append(K*weight(n,b,c,d))
        K *= prod((n+0.5+s)*(n+0.5+d+s) for s in S)
        K /= (16*(n+1)*(n+1+d)*(2*n+1+d)*(2*n+2+d)
              * prod(n+1+d/2+w for w in V))
    right = (2**(2*d+5)*gamma(1+d)**2/pi
             *prod(gamma(1+d/2+w) for w in V)
             /prod(gamma(0.5+d+s) for s in S))
    return fsum(terms), right


if __name__ == "__main__":
    check_operator()
    check_weight()
    print("Exact polynomial checks passed.")
    for b,c,d in [(0.,0.,0.), (.07,.03,0.), (.08,-.04,1.), (.04,.09,3.),
                  (.11,-.03,0.45), (.05,.09,-.18)]:
        left, right = evaluate(b,c,d)
        if (b,c,d) == (0,0,0):
            right = 32/pi**3
        error = abs(left/right-1)
        if not isclose(left,right,rel_tol=2e-12,abs_tol=0):
            raise ArithmeticError((b,c,d,left,right))
        print(f"b={b:5.2f}  c={c:5.2f}  d={d:5.2f}  relative error {error:.2e}")
