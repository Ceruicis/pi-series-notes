"""Exact square and constant-term checks for the Almkvist--Guillera series.

Only the Python standard library is needed.  The proof gives degree <= 17
for the numerator of the telescoping identity after clearing denominators.
The 18 positive interpolation nodes and the value at zero are all exact.
"""

from fractions import Fraction
from itertools import permutations
from math import comb, factorial, prod

if not __debug__:
    raise SystemExit("Run without -O or -OO to enable exact checks.")

ZERO_EXPONENTS = (0, 0, 0, 0)


class LaurentPolynomial:
    def __init__(self, terms):
        self.terms = {powers: coefficient for powers, coefficient in terms.items() if coefficient}

    @staticmethod
    def constant(value):
        return LaurentPolynomial({ZERO_EXPONENTS: value})

    @staticmethod
    def variable(axis):
        return LaurentPolynomial({tuple(int(i == axis) for i in range(4)): 1})

    def __add__(self, other):
        if isinstance(other, int):
            other = self.constant(other)
        terms = self.terms.copy()
        for powers, coefficient in other.terms.items():
            terms[powers] = terms.get(powers, 0) + coefficient
        return LaurentPolynomial(terms)

    __radd__ = __add__

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            return LaurentPolynomial({p: c * other for p, c in self.terms.items()})
        terms = {}
        for lhs, a in self.terms.items():
            for rhs, b in other.terms.items():
                powers = tuple(i + j for i, j in zip(lhs, rhs))
                terms[powers] = terms.get(powers, 0) + a * b
        return LaurentPolynomial(terms)

    __rmul__ = __mul__

    def shift(self, axis, exponent):
        return LaurentPolynomial({
            powers[:axis] + (powers[axis] + exponent,) + powers[axis + 1:]: coefficient
            for powers, coefficient in self.terms.items()
        })

    def coefficient(self, axis, exponent):
        return LaurentPolynomial({
            powers[:axis] + (0,) + powers[axis + 1:]: coefficient
            for powers, coefficient in self.terms.items() if powers[axis] == exponent
        })

    def degree(self, axis):
        return max((powers[axis] for powers in self.terms), default=-1)

    def derivative(self, axis):
        return LaurentPolynomial({
            powers[:axis] + (powers[axis] - 1,) + powers[axis + 1:]: coefficient * powers[axis]
            for powers, coefficient in self.terms.items() if powers[axis]
        })


def exact_quotient(dividend, divisor, axis, leading):
    """Divide in one variable, using the given leading coefficient."""
    quotient = LaurentPolynomial.constant(0)
    for exponent in range(dividend.degree(axis), 0, -1):
        coefficient = dividend.coefficient(axis, exponent)
        if leading is not None:
            coefficient = exact_quotient(coefficient, leading, 1, None)
        term = coefficient.shift(axis, exponent - 1)
        quotient += term
        dividend -= term * divisor
    assert not dividend.terms
    return quotient


def determinant(rows):
    result = LaurentPolynomial.constant(0)
    for permutation in permutations(range(len(rows))):
        sign = (-1) ** sum(
            permutation[i] > permutation[j]
            for j in range(len(rows)) for i in range(j)
        )
        term = LaurentPolynomial.constant(sign)
        for row, column in zip(rows, permutation):
            term *= row[column]
            if not term.terms:
                break
        result += term
    return result


def residue_numerator():
    s, t, w, v = [LaurentPolynomial.variable(axis) for axis in range(4)]
    A, B, U = 1 + s, 1 - s, t - 1
    D, E = 2 - s*s, 2 - t*t
    w0 = A * (U + 2)
    T, T0 = 5 - w - v, 5 - w0 - v
    F = w - w0
    G = (t - s) * v - U * (1 - A * U)
    R = ((v + U) * (D - v - A * U)).shift(3, -1)
    BU_squared = B * B * U * U
    M = D * (-(T + T0) + (BU_squared * (w + w0)).shift(2, -2).shift(3, -2))
    difference = D * (T0 * T0 - BU_squared.shift(3, -2)) - E * R * R
    N = exact_quotient(difference.shift(3, 2), G, 3, t - s).shift(3, -2)

    L = ((1 - s*s) * (t*t - 1)).shift(2, -1).shift(3, -1)
    assert not (D*(T*T - L*L) - E*R*R - F*M - G*N).terms

    zero = LaurentPolynomial.constant(0)
    entries = [R, M, N, F, G]
    first = [R, 2*M, 2*N, zero, zero]
    derivatives = [[entry.derivative(axis) for entry in entries] for axis in range(4)]
    L0 = determinant([first, *derivatives])
    L1 = determinant([first, derivatives[0], [R, zero, zero, zero, zero], *derivatives[2:]])
    numerator = -w * v * (E * L0 - t * L1)

    limits = (range(12), range(10), range(-2, 3), range(-4, 5))
    assert all(all(exponent in limit for exponent, limit in zip(powers, limits))
               for powers in numerator.terms)
    return numerator


def cosine_moment(exponent):
    if exponent % 2:
        return Fraction(0)
    return Fraction(comb(exponent, exponent // 2), 4 ** (exponent // 2))


def left_moment(n, power):
    total = Fraction(0)
    for j in range(power + 1):
        degree = 2*n + j
        total += comb(power, j) * sum(
            (degree - 1 - m) * cosine_moment(m) for m in range(degree - 1)
        )
    return total / cosine_moment(2*n)


def right_moment(n, power):
    return sum(comb(power, j) * cosine_moment(2*n + j)
               for j in range(power + 1)) / cosine_moment(2*n)


def residue_weight(n, numerator):
    left = [left_moment(n, i) for i in range(6)]
    right = [right_moment(n, j) for j in range(5)]
    result = Fraction(0)
    for (i, j, p, q), coefficient in numerator.terms.items():
        if i % 2 or j % 2 or p > 2*n or q > 2*n:
            continue
        ratio = Fraction(
            factorial(6*n + 4 - p - q) * factorial(2*n)**2,
            factorial(6*n) * factorial(2*n - p) * factorial(2*n - q),
        ) * Fraction(5)**(p + q - 5)
        result += coefficient * left[i // 2] * right[j // 2] * ratio
    return result / (12 * (n + 1) * (n + 2))


def telescoper(n):
    coefficients = [0, 18144, 264260, 646148, 757224, 545408, 187136]
    return Fraction(sum(c * n**i for i, c in enumerate(coefficients)), 28125 * (n + 1)**3)


def main():
    numerator = residue_numerator()
    assert residue_weight(0, numerator) == Fraction(530229, 3906250)
    for n in range(19):
        ratio = Fraction(prod(range(6*n + 1, 6*n + 7)), 10**6 * (n + 1)**6)
        target = Fraction(16 * (532*n*n + 126*n + 9), 1125)
        assert residue_weight(n, numerator) == target + ratio * telescoper(n + 1) - telescoper(n)
    print("Square decomposition and all 19 exact weight checks passed.")


if __name__ == "__main__":
    main()
