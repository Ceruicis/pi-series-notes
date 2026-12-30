# pi-series-notes

A collection of geometric and analytic proofs of Ramanujan-type series for $1/\pi$, $1/\pi^2$ and $1/\pi^3$. Methods include contour integration, Stokes’ theorem, sphere degrees, complementary periods and Wilf–Zeilberger identities.

## Proofs for the $1/\pi^2$ atlas

- [Sphere degrees and residues](sphere-series/atlas-more/) gives proofs of A, E±, G±, J±, K−, M±, N± and O−. These 13 entries bring the [original list](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2) to **34 proved series out of 38**. AG5, B± and Q remain conjectural in the atlas. The [Chinese index](sphere-series/atlas-more/README_zh.md) links the manuscripts to their certificates.
- [Six additional evaluations](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/more) include [T24a](sphere-series/atlas-more/T24a_zh.md), three directions of [one WZ pair](sphere-series/atlas-more/linear_pair_zh.md), and two rational arguments for the order-25 series, [MN1](sphere-series/atlas-more/mn_wz_zh.md) and [MN2](sphere-series/atlas-more/mn2_wz_zh.md). [Four identities with finite-sum coefficients](sphere-series/atlas-more/finite_pullbacks_zh.md) form a separate group. Both groups have their own counts.
- [Four series from sphere degrees](sphere-series/atlas/) proves N15, N18, C and D. The [paper](sphere-series/atlas/four-series.pdf) gives each map and its degree. The [N15 check](sphere-series/atlas/n15.py) and [other three checks](sphere-series/atlas/jacobians.py) recover the weights from the determinants.
- [A quintic WZ family](quintic-wz/) proves F±, H−, I±, L− and P± in the [original atlas](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2). The [paper](quintic-wz/quintic-wz.pdf) derives the general formula. The [generator](quintic-wz/generate.py) and [independent checks](quintic-wz/verify.py) reproduce all 36 examples with $a\le6$, including the [28 additional examples](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/quintic) listed separately.

## Two proofs to start with

| Series | Sum | Method | Files |
|:---|:---|:---|:---|
| [Chow V](https://mathoverflow.net/q/514194) | $3993\sqrt{33}/\pi^2$ | A map of degree eight to the five-sphere | [PDF](sphere-series/papers/c3993.pdf) · [TeX](sphere-series/papers/c3993.tex) · [Checks](sphere-series/checks/c3993.py) |
| [Guillera at $-1/48$](torus-flux/) | $48/\pi^2$ | A flux integral on a three-dimensional torus | [PDF](torus-flux/g48.pdf) · [TeX](torus-flux/g48.tex) · [Checks](torus-flux/checks/g48.py) |

In Chow V, two auxiliary functions have poles on the diagonal. The poles cancel in the coordinates of the map. A bound on the series then determines its integer degree. In Guillera's series, the zero set on a finite cover consists of 24 circles. Integrating along them determines the flux, and averaging over cube roots of unity recovers the weight $252n^2+63n+5$.

## Where sphere degree meets period pairing

[N08 and N09](period-pairing/sphere-degree/) share a single map on two tori. The winding numbers along the equator give degrees $1$ and $0$. A Wronskian fixes the coefficient of the sphere's area form. The sum and difference of the integrals yield two different cubic weights. The resulting series evaluate to $199927/\pi^2$ and $28561\sqrt{13}/\pi^2$.

[Proof](period-pairing/sphere-degree/n08-n09.pdf) · [TeX](period-pairing/sphere-degree/n08-n09.tex) · [Exact checks](period-pairing/sphere-degree/verify.py)

## Period pairing

The [period-pairing collection](period-pairing/) lists [twelve formulas](period-pairing/formulas.md). Two other notes develop the method independently of sphere degree.

- [Nine series for $1/\pi^2$](period-pairing/nine-series.pdf) shows how changing the slope of a staircase in a double sum changes the series. Pages 3–4 derive three different series from the same two expansions.
- [Gourevitch's series and Au's three-parameter formula](period-pairing/gourevitch-au/gourevitch-au.pdf) proves the $32/\pi^3$ identity directly, then derives the general summation by shifting the diagonal.

The checks for these two notes run with Python 3.9 or newer and use only the standard library. From the repository root, run

```sh
python period-pairing/verify.py
python period-pairing/gourevitch-au/verify.py
```

## Other collections and verification

- [Seven proofs by sphere degree](sphere-series/) includes Chow II–V, two Guillera series and the Almkvist–Guillera series. The [collected paper](sphere-series/sphere-series.pdf) starts with the common determinant formula.
- [Torus flux](torus-flux/) gives the three-dimensional proof of Guillera's series at $-1/48$.
- [Lean 4 formalization](lean/lean360-source/) covers Chow III, with sum $360/\pi^2$.

From the repository root, use a Python virtual environment and run

```sh
python -m pip install -r sphere-series/requirements.txt
python sphere-series/verify.py
python torus-flux/checks/g48.py
python period-pairing/sphere-degree/verify.py
```

The manuscripts are AI-assisted research drafts. The Python scripts check the finite algebra and compare numerical values. The analytic arguments are in the papers.
