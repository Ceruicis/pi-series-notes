# pi-series-notes

A collection of proofs of Ramanujan-type series for $1/π$ and $1/π²$, with an emphasis on geometric and analytic methods. The central idea is to evaluate torus integrals in two different ways, connecting hypergeometric series and constant-term identities with contour integration, Stokes’ theorem, and the topological degree of maps between manifolds.

## Two proofs to start with

| Series | Sum | Method | Files |
|:---|:---|:---|:---|
| [Chow V](https://mathoverflow.net/q/514194) | $3993\sqrt{33}/\pi^2$ | A map of degree eight to the five-sphere | [PDF](sphere-series/papers/c3993.pdf) · [TeX](sphere-series/papers/c3993.tex) · [Checks](sphere-series/checks/c3993.py) |
| [Guillera at $-1/48$](torus-flux/) | $48/\pi^2$ | A flux integral on a three-dimensional torus | [PDF](torus-flux/g48.pdf) · [TeX](torus-flux/g48.tex) · [Checks](torus-flux/checks/g48.py) |

In Chow V, two auxiliary functions have poles on the diagonal. The poles cancel in the coordinates of the map. A bound on the series then determines its integer degree. In Guillera's series, the zero set on a finite cover consists of 24 circles. Integrating along them determines the flux, and averaging over cube roots of unity recovers the weight $252n^2+63n+5$.

## Collections and verification

- [Seven proofs by sphere degree](sphere-series/) includes Chow II–V, two Guillera series and the Almkvist–Guillera series. The [collected paper](sphere-series/sphere-series.pdf) starts with the common determinant formula.
- [Torus flux](torus-flux/) gives the three-dimensional proof of Guillera's series at $-1/48$.
- [Lean 4 formalization](lean/lean360-source/) covers Chow III, with sum $360/\pi^2$.

From the repository root, use a Python virtual environment and run

```sh
python -m pip install -r sphere-series/requirements.txt
python sphere-series/verify.py
python torus-flux/checks/g48.py
```

The manuscripts are AI-assisted research drafts. The Python scripts check the finite algebra and compare numerical values. The analytic arguments are in the papers.
