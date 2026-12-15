# Gourevitch's series and Au's three-parameter formula

[Read the eight-page note](gourevitch-au.pdf) · [LaTeX source](gourevitch-au.tex) · [Verification script](verify.py)

The note proves

$$
\sum_{n=0}^{\infty}
\frac{(1/2)_n^7}{64^n(n!)^7}
(168n^3+76n^2+14n+1)=\frac{32}{\pi^3}
$$

directly from two complementary Legendre periods. A second argument gives Au's three-parameter summation. It varies the two periods and moves the dividing line in the index lattice to $i=j+d$, where $d=b+c-2a$. The gamma quotient in the general formula reduces to $32/\pi^3$ at $a=b=c=0$.

## Reading guide

| Pages | Contents |
|---|---|
| 1 | Both statements and the zero-parameter specialization |
| 2–3 | Direct proof, including the cancellation at the singular endpoint |
| 4–5 | Adjoint equations and the connection coefficient obtained from series asymptotics |
| 6–7 | The shifted diagonal, its two edges, and the beta integrals |
| 8 | Gamma normalization and the uniqueness argument for complex shifts |

All proof steps use the notation defined in the note. Standard background includes power series, elementary complex analysis, and the gamma and beta functions. No other manuscript, online service, or computer algebra package is needed to read the proofs.

## Check the algebra

Run the following command in this directory with Python 3.9 or later. The script uses only the standard library.

    python verify.py

The script checks the differential identity (5) and the polynomial reduction of (7) with rational arithmetic on interpolation grids. It also compares 60 terms of the summation with the gamma quotient at six points, including zero and two nonintegral shifts. Those floating-point examples are consistency checks. The analytic proof is in the note.

## Rebuild the PDF

The compiled PDF is ready to read offline. To rebuild it, keep the supplied [vector diagram](diagonals.pdf) beside the source. Run XeLaTeX twice with a standard TeX installation containing amsmath, amssymb, geometry, xcolor, graphicx, and hyperref.

    xelatex gourevitch-au.tex
    xelatex gourevitch-au.tex

Alternatively, run Tectonic with a locally available TeX bundle.

    tectonic gourevitch-au.tex

The [figure source](draw_diagonals.py) is optional. To regenerate the diagram, run the following command in a Python environment with ReportLab installed.

    python draw_diagonals.py

## Attribution

The general summation is [Kam Cheong Au, *Discovering hypergeometric series with harmonic numbers via Wilf–Zeilberger seeds*, Example V, p. 20](https://arxiv.org/pdf/2602.08721#page=20). The note uses a period-pairing argument. The link is provided for comparison with the original statement.
