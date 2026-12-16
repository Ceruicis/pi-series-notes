# Period pairing for Ramanujan-type series

[Formula list](formulas.md) · [Nine series for $1/\pi^2$](nine-series.pdf) · [Gourevitch and Au](gourevitch-au/gourevitch-au.pdf) · [N08 and N09](sphere-degree/n08-n09.pdf)

This directory contains three independent notes. Each includes its definitions, endpoint arguments and evaluation of the multiplicative constants. The PDFs can be read offline. The optional references at the end of this page are for historical context.

## Reading the proofs

The first note treats nine geometrically convergent series with a single Pochhammer quotient and a polynomial of degree at most five. The labels agree with the formula list. A useful first comparison is M2.1 versus S3. They have the same upper and lower parameters. Changing the second period expansion and the line of summation changes both the sign of the ratio and the polynomial.

| Pages | Results | Main calculation |
|---|---|---|
| [1–2](nine-series.pdf#page=1) | Common argument | Pair two squared solutions and sum the derivative over complementary sets of indices. |
| [3–4](nine-series.pdf#page=3) | M1.1, M2.1, M1.2 | Keep both expansions fixed and change the direction of the staircase. |
| [5](nine-series.pdf#page=5) | L2.1 | Keep the lower parameter $9/10$ to obtain a quintic weight. |
| [6](nine-series.pdf#page=6) | S1 | The three boundary integrals give the cubic in the $1920/\pi^2$ formula. |
| [7](nine-series.pdf#page=7) | S3 | Reflection reduces the integral to three elementary moments. |
| [8](nine-series.pdf#page=8) | W1.1 | Pair the periods before squaring and evaluate the first integral by a cutoff. |
| [9](nine-series.pdf#page=9) | S7 | Pair an analytic solution with a square-root branch. |
| [10](nine-series.pdf#page=10) | D1 | Pair equal-index coefficients. Compare two finite lattice paths to accelerate the endpoint limit. |

The [second note](gourevitch-au/README.md) gives a direct proof of Gourevitch's $1/\pi^3$ series and a proof of Au's three-parameter identity. W1.1 and Gourevitch's series share the ratio $1/64$. In one case the beta integral divides a first-order Wronskian by a multiple of $\pi$. In the other it divides a multiple of the squared Wronskian by a multiple of $\pi$.

The [third note](sphere-degree/) combines period pairing with [sphere degree](../sphere-series/). In N08 and N09, a pairing of two solutions stays constant along an algebraic curve. Its value determines the logarithmic residues at the two poles of a map to $S^2$. Reversing the orientation of one torus selects a different cubic weight.

## Checks and source files

For the first two notes, run these commands from this directory with Python 3.9 or newer. Both use only the standard library.

    python verify.py
    python gourevitch-au/verify.py

The first script uses [series.json](series.json). In each row, the upper and lower lists include repetitions, the polynomial coefficients are in descending order, and the right side is the coefficient times the square root of the radicand divided by the specified power of $\pi$. For each of the nine series the script compares the first 16 terms exactly with a separate calculation from the proof. It then compares the first 480 terms with the stated value using 85-digit decimal arithmetic. These finite tests check transcription and algebra. The proofs justify convergence and the infinite sums.

For N08 and N09, use Python 3.10 or newer and [the separate verification script](sphere-degree/verify.py). It checks the polynomial identities and encloses both sides of each formula in rational intervals.

    python -m pip install sympy==1.14.0
    python sphere-degree/verify.py

To rebuild the notes, run XeLaTeX twice on each source file in its own directory. The first two notes also build with Tectonic and a local bundle. The second note's vector figure is included.

    xelatex nine-series.tex
    xelatex nine-series.tex
    cd gourevitch-au
    xelatex gourevitch-au.tex
    xelatex gourevitch-au.tex
    cd ../sphere-degree
    xelatex n08-n09.tex
    xelatex n08-n09.tex

## Further reading

- [Chow's MathOverflow question](https://mathoverflow.net/questions/514194/) gives the setting for S1. The [period-pairing answer](https://mathoverflow.net/a/518216) describes the staircase construction.
- [Almkvist and Guillera, Table 3](https://arxiv.org/pdf/1009.5202#page=10) gives examples including M1.1, M2.1 and S3.
- [Campbell, p. 6](https://arxiv.org/pdf/2502.15249#page=6) lists the series in S7.
- [Chu, Section 2](https://arxiv.org/abs/2103.07872) gives the finite-inversion context for D1. Page 10 supplies a direct proof by exchanging adjacent steps.
- [Au, Example V](https://arxiv.org/pdf/2602.08721#page=20) gives the general gamma quotient in the second note.
