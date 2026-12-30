# Seven series for $1/\pi^2$ from maps to the five-sphere

[Collected paper · 26 pages](sphere-series.pdf) · [Self-contained LaTeX](sphere-series.tex) · [Exact checks](checks/) · [Build and verify](#build-and-verify)

The companion paper [Four series from sphere degrees](atlas/) treats N15 and C on $S^4$, and N18 and D on $S^5$. It includes a [standalone PDF](atlas/four-series.pdf) and exact checks.

The [further atlas proofs](atlas-more/) cover 13 more entries by sphere degrees and residues, including a six-sphere construction for N±. The same directory contains six additional hypergeometric evaluations and four identities with finite-sum coefficients.

Each proof evaluates a torus integral twice. The degree is an integer. In Chow V, a short tail estimate determines it. In the other cases, we count signed preimages of a regular value. Extracting a constant term from the same integral gives the series, including its polynomial weight.

Start with [Chow III](papers/c360.pdf) for a trigonometric example in which all sixteen local degrees are positive. For the proof without a matrix factorization, go directly to [Guillera's negative sextic series](papers/g80.pdf).

For a related example on the two-sphere, see [N08 and N09](../period-pairing/sphere-degree/). There a pair of hypergeometric periods supplies the coefficient of the area form, and the equatorial winding numbers give the degrees.

## Papers

Here $q$ is the limiting ratio of consecutive summands, including its sign. The degree belongs to the particular map used in the linked proof. Every standalone TeX file includes its own definitions and references.

| Series | $q$ | Degree | Sum | Paper | Algebra |
|:---|:---:|---:|---:|:---|:---|
| Chow II | $84375/131072$ | 2 | $1920/\pi^2$ | [PDF](papers/c1920.pdf) · [TeX](papers/c1920.tex) | [Python](checks/c1920.py) |
| Chow III | $3125/15552$ | 16 | $360/\pi^2$ | [PDF](papers/c360.pdf) · [TeX](papers/c360.tex) | [Python](checks/c360.py) |
| Chow IV | $(1024/2401)^2$ | 8 | $16807/\pi^2$ | [PDF](papers/c16807.pdf) · [TeX](papers/c16807.tex) | [Python](checks/c16807.py) |
| Chow V | $2^{16}/11^6$ | 8 | $3993\sqrt{33}/\pi^2$ | [PDF](papers/c3993.pdf) · [TeX](papers/c3993.tex) | [Python](checks/c3993.py) |
| Guillera, eighths | $1/2401$ | 4 | $56\sqrt{7}/\pi^2$ | [PDF](papers/g2401.pdf) · [TeX](papers/g2401.tex) | [Python](checks/g2401.py) |
| Almkvist–Guillera | $(3/5)^6$ | 4 | $375/(4\pi^2)$ | [PDF](papers/ag.pdf) · [TeX](papers/ag.tex) | [Python](checks/ag.py) |
| Guillera, negative sextic | $-1/80^3$ | 1 | $128\sqrt{5}/\pi^2$ | [PDF](papers/g80.pdf) · [TeX](papers/g80.tex) | [Python](checks/g80.py) |

## The common calculation

Give the unit sphere its boundary orientation and let $\omega_5$ denote its volume form. For a smooth map $\Phi\colon\mathbb T^5\to S^5$ we use

$$
\mathcal A(\Phi)=\frac{1}{(2\pi)^5}\int_{\mathbb T^5}\Phi^*\omega_5
=\frac{\deg\Phi}{32\pi^2}.
$$

The factor comes from $\mathrm{vol}(S^5)=\pi^3$. The first six proofs represent this integral by a weighted determinant. Chow V and the positive sextic proof both add a circle to a four-angle square identity. In Chow V, the auxiliary factors have poles along $z=w$. The poles cancel in the map itself. The four-dimensional map has degree 4 and the added angle doubles it.

The negative sextic case uses a real map of degree one. Two applications of Stokes' theorem and a shrinking three-sphere identify its Jacobian integral with a scalar rational period. The equality holds after integration. The real Jacobian and the rational integrand need not agree pointwise.

## The identities

<details>
<summary>Chow II–V</summary>

```math
\begin{aligned}
&\sum_{n\ge0}\frac{(3n)!(5n)!}{2^{15n}(2n)!(n!)^6}
\frac{6671n^3+5278n^2+1185n+90}{2n+1}=\frac{1920}{\pi^2}.\\
&\sum_{n\ge0}\frac{(4n)!(5n)!}{12^{5n}((2n)!)^2(n!)^5}
\frac{2924n^3+2247n^2+445n+30}{2n+1}=\frac{360}{\pi^2}.\\
&\sum_{n\ge0}\frac{(8n)!}{7^{8n}((2n)!)^2(n!)^4}
\frac{209610n^3+149637n^2+25824n+1440}{2n+1}
=\frac{16807}{\pi^2}.\\
&\sum_{n\ge0}\frac{(12n)!}{33^{6n}(6n)!(2n)!(n!)^4}
\frac{534060n^3+363222n^2+51776n+2240}{2n+1}
=\frac{3993\sqrt{33}}{\pi^2}.
\end{aligned}
```

</details>

<details>
<summary>Guillera and Almkvist–Guillera</summary>

Use the rising factorial $(a)_n=\prod_{k=0}^{n-1}(a+k)$ and let $(a_1,\ldots,a_m)_n$ denote the product of the corresponding rising factorials.

```math
\begin{aligned}
&\sum_{n\ge0}\frac{(\tfrac18,\tfrac38,\tfrac12,\tfrac58,\tfrac78)_n}{(n!)^5}
\frac{1920n^2+304n+15}{2401^n}=\frac{56\sqrt7}{\pi^2}.\\
&\sum_{n\ge0}\frac{(6n)!}{10^{6n}(n!)^6}(532n^2+126n+9)=\frac{375}{4\pi^2}.\\
&\sum_{n\ge0}\frac{(6n)!}{(n!)^6}\frac{(-1)^n(5418n^2+693n+29)}{2880^{3n}}
=\frac{128\sqrt5}{\pi^2}.
\end{aligned}
```

</details>

## Finding the square in Chow V

The [optional search](checks/search_c3993.py) (`python checks/search_c3993.py`) recovers $h=33/4$ without supplying either the height or the cubic weight. Put $z=e^{iu}$, $w=e^{iv}$, $x=2\cos u$, $y=2\cos v$ and $\sigma=4\sin u\sin v$. Factor the monic polynomial $D_m(x)=\sin(mu)/\sin u$ as $P R H$ with rational monic factors of degrees at most $2,2,1$ respectively. These bounds give $m\le6$.

With $\lambda=(zw-1)/(z-w)$ and $V=(4-xy-\sigma)/2$, try

$$
 A=-(1+\lambda)P(x)R(y),\quad
 B=-(1-\lambda)P(y)R(x),\quad C=-V H(x)H(y).
$$

Then $ABC=4\sin(mu)\sin(mv)$. To find a square, use $(y-x)\lambda=(4-xy+\sigma)/2$ to write $G=-A-B-C$ as a polynomial. The factor $P(x)R(y)-P(y)R(x)$ is divisible by $y-x$. Seek

$$
 G+h=(\alpha\sigma+\beta xy+e(x+y)+f)^2.
$$

Reduce both sides using $\sigma^2=(4-x^2)(4-y^2)$. The coefficients of $1$ and $\sigma$ have degree at most two in each variable, so nine rational grid points suffice for an exact identity test. The script checks 24 allocations. Up to the overall sign of the square root, two succeed. They differ by shifting both angles by $\pi$ and interchanging $A,B$. One gives $m=6$, $P=x(x+1)$, $R=x^2-3$, $H=x-1$ and $G+33/4=(\sigma+x+y+1/2)^2$. The proof chooses $Q=-(\sigma+x+y+1/2)$ for the stated orientation.

## Build and verify

All PDFs are included. To typeset any one manuscript, run pdfLaTeX twice on its TeX file. A full TeX Live installation provides the packages used here, including Latin Modern, AMS-LaTeX, mathtools, microtype, titlesec and bookmark.

```sh
pdflatex -halt-on-error sphere-series.tex
pdflatex -halt-on-error sphere-series.tex
```

For edits, use [sphere-series.tex](sphere-series.tex) as the master file. Keep the `%% PART` markers in place. [build.py](build.py) regenerates the seven TeX files in `papers/` and typesets all eight PDFs in temporary build directories. It overwrites the generated copies. Use `python build.py --tex-only` to refresh just the standalone TeX files.

```sh
python build.py
```

Use Python 3.10 or later with the packages in `requirements.txt`. In a fresh virtual environment, run the following commands from `sphere-series/`.

```sh
python -m pip install -r requirements.txt
python verify.py
```

[verify.py](verify.py) runs the seven algebra certificates and then [an independent numerical comparison](checks/values.py). Run Python with assertions enabled. Chow II–IV use SymPy. The Chow V certificate uses only the standard library. The two Guillera cases use python-flint. The positive sextic certificate and the decimal comparison use only the Python standard library.

- The Chow scripts check the factorizations, determinant reductions, Fourier projections and cubic weights.
- The eighths script computes the surviving Fourier modes and their three rational coefficients before averaging over fourth roots of unity.
- The positive sextic script checks the polynomial division and the finite interpolation certificate. The proof bounds the numerator degree by 17, so 18 exact evaluations suffice. The endpoint is checked separately.
- The negative sextic script checks the Jacobian numerator, the divergence and tangency identities, the local expansions, and the coefficient table modulo three.

The numerical check sums 480 terms at 100-digit working precision and requires a relative discrepancy below $10^{-80}$ in each case. It is a diagnostic. Convergence, orientations and the applications of Stokes' theorem are justified in the manuscripts.

## Scope and sources

This collection presents seven sphere-degree proofs. Chow's first factorial identity, with constant $2187$, has no sphere-degree proof here.

- [Timothy Chow, MathOverflow question 514194](https://mathoverflow.net/q/514194) supplies the numbering and the four factorial sums.
- [Yaoran Yang and Yutong Zhang, *Proof of a conjectural formula of Guillera for 1/π²*](https://hexagonmath.org/2611.00880v1) gives the algebraic construction used in the eighths case.
- [Gert Almkvist and Jesús Guillera, *Ramanujan-like series for 1/π² and String Theory*](https://arxiv.org/abs/1009.5202), equation (1), gives the positive sextic formula.
- [Jesús Guillera, *A new method to obtain series for 1/π and 1/π²*](https://doi.org/10.1080/10586458.2006.10128943), equation (3–4), records the negative sextic formula.

These are AI-assisted research drafts. The scripts support independent review of the finite calculations.

