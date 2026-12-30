# Sphere degrees, residues and WZ sums for $1/\pi^2$

[中文索引和核验说明](README_zh.md) · [Original atlas](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2) · [Additional evaluations](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/more) · [Finite sums](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/finite)

This directory contains proofs for **13 entries** of the original atlas. The manuscripts are in Chinese. The table links each proof to its algebraic checks. The signs on the IDs follow the atlas, so the two branches of a quadratic evaluation may have different constants.

| Atlas IDs | Order | Construction | Verification |
|:---|---:|:---|:---|
| [A](A_zh.md) | 7 | A square completion on a triple cover and a map to the four-sphere | [Determinant](a6proof.py) · [Certificate](A_certificate.json) |
| [E+, E−](E_zh.md) | 18 | Two conjugate values and opposite degrees on the four-sphere | [Calculation](eproof.py) · [Certificate](E_certificate.json) |
| [G+, G−, J+, J−](GJ_zh.md) | 18 | Two factorizations of the same discriminant | [Calculation](gjproof.py) · [G](G_certificate.json) · [J](J_certificate.json) |
| [K−](K_minus_zh.md) | 18 | A degree of $-4$ on the four-sphere | [Curve](check_k_curve.py) · [Calculation](kproof.py) · [Certificate](K_minus_certificate.json) |
| [M+, M−](M_zh.md) | 25 | [Conjugate points on a genus-two curve](M_construction_zh.md) and two residues | [Calculation](mproof.py) · [Certificate](M_certificate.json) |
| [N+, N−](N_zh.md) | 25 | [Six marked points](N_construction_zh.md) and [a map to the six-sphere](suspension_zh.md) | [Calculation](n6proof.py) · [Certificate](N_certificate.json) |
| [O−](O_zh.md) | 26 | A differential identity for a double series along a rational curve, followed by Stokes' theorem | [Differential identity](osolve.py) · [Calculation](oproof.py) · [Certificate](O_certificate.json) |

For an example of the method, start with [A](A_zh.md). The degree fixes an integral up to an integer. Expanding the same integral gives a rational weight $T(n)$. A forward difference changes that weight to the polynomial in the atlas. The JSON files store the two rational functions in this last step. Each polynomial uses ascending powers, with two coefficient lists for the basis $1,\sqrt{2}$ in a numerator.

## Six additional hypergeometric evaluations

| ID | Ratio $q$ | Method | Check |
|:---|:---|:---|:---|
| [W1](linear_pair_zh.md) | $1/64$ | WZ step $(1,1)$ | [Generator](linear_pair.py) |
| [W2](linear_pair_zh.md) | $-5^5/2^{19}$ | WZ step $(1,2)$ | [Generator](linear_pair.py) |
| [T0](linear_pair_zh.md) | $16/729$ | WZ step $(1,3)$ and [a second proof](T0_WZ_zh.md) | [Second certificate](verify_T0.py) |
| [T24a](T24a_zh.md) | $16(\sqrt{2}-1)^{16}/5^{10}$ | Degree two on the four-sphere | [Calculation](t24proof.py) · [Certificate](T24a_certificate.json) |
| [MN1](mn_wz_zh.md) | $-2^{32}/(3^{15}5^5)$ | WZ step $(1,5)$ | [Generator](mn_wz.py) |
| [MN2](mn2_wz_zh.md) | $-2^{24}/(3^{15}5^5)$ | WZ step $(1,4)$ | [Generator](mn2_wz.py) |

MN1 and MN2 share the Pochhammer quotient of M± and N±. The five rational values of $q$ in this table fall outside the original atlas's odd-prime condition. The six entries have a [separate count](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/more). The two proofs of T0 count once.

The [four identities with finite-sum coefficients](finite_pullbacks_zh.md) form their own group. They include a binomial transform, a Chebyshev family and two evaluations with the same integer coefficients. Equation (6) derives the negative sign in the coefficient asymptotic. [Checks](verify_finite_pullbacks.py)

The [shifted WZ pair](linear_shift_zh.md) and the [two shifted order-25 formulas](mn_shift_zh.md) give continuous identities. The [section bounds](elliptic_low_zh.md) and [integral reductions](twins_zh.md) concern particular constructions. The reductions for B± leave the evaluation of the resulting integrals open.

## Verification

Run these commands from this directory, with Python assertions enabled. The first command uses only the standard library and verifies the final telescoping identities for all nine certificates.

~~~sh
python read_certificates.py
python -m pip install -r requirements.txt
python verify_all.py
~~~

The full run rebuilds the certificates in a temporary directory and checks the WZ identities, companion formulas and reductions. The manuscripts give the arguments for convergence, contour choices and orientation. Numerical comparisons check the examples.

With a checkout of [the atlas](https://github.com/Ceruicis/reciprocal-of-pi-atlas), one additional command compares the exact parameters, ratios, polynomial coefficients and right-hand sides for all 19 hypergeometric series.

~~~sh
python check_atlas.py /path/to/reciprocal-of-pi-atlas
~~~
