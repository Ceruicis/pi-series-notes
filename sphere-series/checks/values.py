"""Independent high-precision checks of all displayed sums.

Only the standard library is needed. These are numerical diagnostics.
The algebraic verifiers next to this file are exact.
"""

from decimal import Decimal as D, localcontext
from math import factorial, prod


def arctan_inverse(n):
    # Alternating Taylor series for arctan(1/n).
    x = 1 / D(n)
    power, total, k = x, D(0), 0
    while True:
        term = power / (2*k + 1)
        if total + term == total:
            return total
        total += term
        power *= -x*x
        k += 1


def evaluate():
    with localcontext() as context:
        context.prec = 100
        pi = 16*arctan_inverse(5) - 4*arctan_inverse(239)
        targets = [D(1920), D(360), D(16807), 56*D(7).sqrt(),
                   D(375)/4, 128*D(5).sqrt(), 3993*D(33).sqrt()]
        names = ["c1920", "c360", "c16807", "g2401", "ag", "g80", "c3993"]
        sums = [D(0)]*len(names)
        eighths = D(1)
        # Use the displayed factorials, independently of the certificate code.
        for n in range(480):
            f, f2, f3, f4, f5, f6, f8 = (factorial(k*n) for k in (1, 2, 3, 4, 5, 6, 8))
            sums[0] += (D(f3*f5*(6671*n**3+5278*n**2+1185*n+90))
                        / (2**(15*n)*f2*f**6*(2*n+1)))
            sums[1] += (D(f4*f5*(2924*n**3+2247*n**2+445*n+30))
                        / (12**(5*n)*f2**2*f**5*(2*n+1)))
            sums[2] += (D(f8*(209610*n**3+149637*n**2+25824*n+1440))
                        / (7**(8*n)*f2**2*f**4*(2*n+1)))
            sums[3] += eighths*(1920*n**2+304*n+15)
            eighths *= D(prod(8*n+j for j in (1, 3, 4, 5, 7))) / (8**5*(n+1)**5*2401)
            sums[4] += D(f6*(532*n**2+126*n+9)) / (10**(6*n)*f**6)
            sums[5] += D((-1)**n*f6*(5418*n**2+693*n+29)) / (2880**(3*n)*f**6)
            sums[6] += (D(factorial(12*n)*(534060*n**3+363222*n**2+51776*n+2240))
                        / (33**(6*n)*f6*f2*f**4*(2*n+1)))
        for name, total, target in zip(names, sums, targets, strict=True):
            error = abs(pi*pi*total/target-1)
            print(f"{name:7}  sum = {total:.22f}   relative error = {error:.2E}")
            if error >= D("1e-80"):
                raise ArithmeticError(f"Numerical check failed for {name}")


if __name__ == "__main__":
    evaluate()

