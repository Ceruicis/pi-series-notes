# Chow’s series for $360/\pi^2$ in Lean 4

The main theorem [`Lean360.chow360`](Lean360.lean) establishes both convergence and the exact sum of Chow’s third series.

$$
\sum_{n=0}^{\infty}
\frac{(4n)!\,(5n)!}{12^{5n}\,((2n)!)^2\,(n!)^5}
\frac{2924n^3+2247n^2+445n+30}{2n+1}
= \frac{360}{\pi^2}.
$$

The proof evaluates the same integral over a four-dimensional torus in two ways. [Localization at four intersection points](Lean360/PairingOrientation.lean) gives $4/(3\pi^2)$, while a [Laurent expansion](Lean360/PairingExpansion.lean) gives $1/270$ times the series. Three finite checks in [`Certificate.lean`](Lean360/Certificate.lean) use `native_decide`.

## Build

The project pins Lean and Mathlib to v4.29.1. Run these commands from the repository root.

```sh
lake exe cache get
lake build Lean360
```
