# A quintic WZ family for $1/\pi^2$

[Proof · 7 pages](quintic-wz.pdf) · [LaTeX](quintic-wz.tex) · [Generator](generate.py) · [Exact checks](verify.py) · [36 examples](examples.json)

A single Wilf–Zeilberger identity gives a series along each admissible lattice direction. Four residues fix the sign of the sum. The path argument on pages 4–5 explains why a single polynomial suffices even when one of the three fifth-parameter blocks has a negative index.

For coprime integers $a\ge1$, $b\ge0$ with $b/a<\sqrt{2\sqrt5-1}$, choose $\epsilon=\pm1$. Omit zeros and cancel opposite entries in the list

$$
M=(5a,5(a+b),5(a-b),-a,-(a+b),-(a-b),-2a,-2a-b,-2a+b,-3a-b,-3a+b).
$$

For each $m$ put $j/|m|$ for $1\le j\le |m|$ in the upper list if $m>0$, and in the lower list otherwise. Cancel common entries with multiplicity. This leaves $A$ above and five ones together with a list $U$ below. Set

$$
q=\left(\frac{625-275\epsilon\sqrt5}{2\cdot5^{15}}\right)^a\prod_{m\in M}|m|^m.
$$

Whenever $q<1$, the generator gives a polynomial $P$ of degree $|A|-3$ and a positive rational $C$ satisfying

$$
\sum_{n=0}^\infty
\frac{\prod_{\alpha\in A}(\alpha)_n}{(1)_n^5\prod_{u\in U}(1+u)_n}
q^n P(n)=\frac{C}{\pi^2}.
$$

Equation (7) of the paper uses $C=1$. In the data both sides are rescaled so the integer coefficient pairs have collective gcd one. Each pair $[x,y]$ represents $x+y\sqrt5$ with the positive square root. The pairs in `P` start with the constant coefficient. The fields `q` and `J` give the ratio and the factor $q/\prod|m|^m$, and `C2` represents $C^2$. Exact integers in coefficient pairs and rational numbers are stored as strings.

## Correspondence with Pi Atlas

There are 36 convergent choices with $a\le6$. Eight belong to the [original list](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2). The table gives the factor by which to multiply **both** sides of each data-file formula to obtain the atlas entry. The sign in an identifier `Va_b±` denotes $\epsilon$. Older atlas identifiers follow their original sign convention.

| Atlas | Generator ID | Order | Multiplier |
|:---|:---|---:|---:|
| [I−](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/I-) | `V1_0+` | 12 | $25\sqrt5$ |
| [I+](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/I+) | `V1_0-` | 12 | $25\sqrt5$ |
| [H−](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/H-) | `V1_1+` | 12 | $50$ |
| [F−](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/F-) | `V2_1+` | 16 | $\sqrt5/5$ |
| [F+](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/F+) | `V2_1-` | 16 | $\sqrt5/5$ |
| [L−](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/L-) | `V2_3+` | 24 | $625$ |
| [P−](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/P-) | `V3_1+` | 24 | $1$ |
| [P+](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/P+) | `V3_1-` | 24 | $-1$ |

The [other 28 examples](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/quintic) form one separate family. [V3_5+](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/quintic/V3_5+) is the example on page 7, also known as T36a.

## Reproduce the calculations

Use Python 3.10 or newer with assertions enabled. Both scripts use only the standard library. Run these commands from this directory.

```sh
python verify.py
python generate.py
python generate.py 3 5 1
```

The first command verifies the bivariate polynomial identity on 136 lattice points, checks all four residues, and evaluates each weight at enough integers to determine it by the proved degree bound. The second reconstructs all 1,620 coefficient pairs by a separate four-point formula and Newton interpolation. The last prints one formula. Substitute any admissible triple or append a file name to write a one-element JSON array.

With the two repositories checked out side by side, `python verify.py ../../reciprocal-of-pi-atlas` also compares all parameters, ratios, coefficients and constants after the eight rescalings above.
