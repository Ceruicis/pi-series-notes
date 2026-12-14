# Guillera's series at $-1/48$

[Four-page paper](g48.pdf) · [Self-contained LaTeX](g48.tex) · [Exact checks](checks/g48.py)

$$
\sum_{n\ge0}\frac{(4n)!(3n)!}{(n!)^7}
\frac{252n^2+63n+5}{(-24^4)^n}=\frac{48}{\pi^2}.
$$

The argument $-1/48$ is the limiting ratio of consecutive summands. The first page derives the equivalent hypergeometric form recorded in [Dembélé, Panchishkin, Voight and Zudilin, equation (1.6)](https://arxiv.org/pdf/1906.07384#page=2).

## How the proof works

Let $h$ be the sum of four unit complex variables whose product is one. A vector field $V$ tangent to the levels of $h$ satisfies $\operatorname{div}V=hD$. We compute the normalized average of $D$ in two ways.

1. On a finite cover, the zero set of $h$ is a union of 24 circles. A regularized divergence identity reduces the average to integrals over those circles. Their crossings give no extra mass. The result is $24/\pi^2$.
2. A four-term constant term produces $(4n)!$. Requiring divisibility by $h$ gives a recurrence that supplies $(3n)!$. Averaging over 27 substitutions by cube roots of unity leaves two symmetric polynomials. Their moments give half the displayed series.

## Reproduce the checks

From this directory, with Python and SymPy installed, run

```sh
python checks/g48.py
```

The script checks tangency, divergence, the polynomial divisions including $n=0$, the recurrence and the final weight. It verifies the projection both by expanding every monomial and by recomputing the two 27-point tables. A separate check sums 80 terms at 100-digit precision and requires relative error below $10^{-90}$.

To rebuild the paper, run the following commands in this directory.

```sh
pdflatex -halt-on-error g48.tex
pdflatex -halt-on-error g48.tex
```

This AI-assisted research draft uses a three-dimensional flux calculation. For the related five-dimensional method, see the [sphere-degree collection](../sphere-series/).
