# Four series from sphere degrees

[Proof · 11 pages](four-series.pdf) · [LaTeX](four-series.tex) · [Pi Atlas](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2)

A rational surface determines the map used in each proof. The pullback of the sphere volume form gives a constant term. Expanding it recovers the polynomial weight, while the oriented degree fixes the multiple of $1/\pi^2$. The first page gives all four parameter lists. Page 7 derives the common five-sphere calculation for N18 and D.

| Atlas entry | Sum | Sphere | Degree | Pages | Algebra |
|:---|---:|:---:|---:|:---:|:---|
| [N15](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/N15) | $2048\sqrt5/\pi^2$ | $S^4$ | $-2$ | 2–4 | [n15.py](n15.py) |
| [C](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/C) | $160000000000\sqrt5/\pi^2$ | $S^4$ | $2$ | 5–6 | [jacobians.py](jacobians.py) |
| [N18](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/N18) | $43740/\pi^2$ | $S^5$ | $2$ | 8–9 | [jacobians.py](jacobians.py) |
| [D](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/D) | $819904241585802240/\pi^2$ | $S^5$ | $-2$ | 10–11 | [jacobians.py](jacobians.py) |

The atlas uses a Pochhammer quotient equal to one at $n=0$. For C and D the conversion from factorials introduces factors $48$ and $241920$ respectively.

## Reproduce the finite calculations

Use Python 3.10 or newer with assertions enabled. From this directory run

```sh
python n15.py
python jacobians.py
```

Both programs use only the standard library. For N15 the first script checks the polynomial divisions, forms the determinant, traces over the two sheets, then verifies 91 vanishing differences of order 23. Page 4 explains the degree bound behind this finite check.

The second script constructs each determinant from the displayed map, solves the exponent equations and verifies the rational identities by coefficient comparison. Run `python jacobians.py N18`, `python jacobians.py C` or `python jacobians.py D` for a single calculation. The proof gives the orientation, degree and convergence arguments.
