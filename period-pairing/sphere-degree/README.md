# N08 and N09 by sphere degree and period pairing

[Paper](n08-n09.pdf) · [Self-contained LaTeX](n08-n09.tex) · [Verification script](verify.py) · [Formula list](../formulas.md#n08)

Why do two different cubic weights give the same normalized sum? Divide the two series by $199927$ and $28561\sqrt{13}$, respectively. The normalized series come from the same pair of torus integrals. Adding the integrals selects N08. Subtracting them selects N09. The second torus has degree zero, so both combinations give the same value.

## The two sums

Write $(x)_k=\prod_{j=0}^{k-1}(x+j)$ and put

$$
S_\lambda=\sum_{n\ge0}\frac{(n+\lambda)_{6n}P_\lambda(n)}
{(2n+1)!(n!)^4\,13^{7n}}.
$$

| Series | $\lambda$ | $P_\lambda(n)$ | $S_\lambda$ |
|:---|:---:|:---|:---|
| N08 | $1$ | $4043160n^3+2748768n^2+402864n+20160$ | $199927/\pi^2$ |
| N09 | $1/2$ | $4043160n^3+2564988n^2+294126n+10395$ | $28561\sqrt{13}/\pi^2$ |

Both have limiting ratio $7^7/(4\cdot13^7)$. Splitting $(n+\lambda)_{6n}=(\lambda)_{7n}/(\lambda)_n$ into residue classes modulo seven gives the parameters in the [formula list](../formulas.md#n08).

## Where the two methods meet

**Geometry.** For $\epsilon=\pm1$, set $a=\epsilon\sqrt{13-8e^{i\beta}}$ and $Z=((a-2)^3-3(a-2))^2-2$. Normalize the vector

$$
(\Re Z-2\cos\gamma,\ \Im Z,\ 2\sin\gamma)
$$

to obtain a map from the torus to $S^2$. Its degree $d_\epsilon$ is the winding number of $(Z-2)/(Z+2)$ along the corresponding $a$-contour. The positive contour encloses three zeros and two poles, counted with multiplicity. The negative contour encloses neither. Hence $d_+=1$ and $d_-=0$.

**Period pairing.** On the algebraic curve where a logarithmic differential has its poles, a bilinear pairing of two Gauss solutions is constant. Reflection cancels one pair of singularities. At the remaining two, the logarithmic coefficients are $3i/\pi$ and $-3i/\pi$. The normalization uses twice the Wronskian $W_{1/3}$ in [Nine series, page 2](../nine-series.pdf#page=2).

**The common integral.** The real part of the differentiated form agrees with $3/\pi$ times the pullback of the sphere's area form up to a smooth exact form. The exact term integrates to zero. Expanding the periods in the same integral and separating the two parities gives

$$
\frac{S_1}{199927}=\frac{d_++d_-}{\pi^2},
\qquad
\frac{S_{1/2}}{28561\sqrt{13}}=\frac{d_+-d_-}{\pi^2}.
$$

Compare the [five-sphere proofs](../../sphere-series/), where the normalized sphere volume itself supplies both inverse powers of $\pi$.

## Reproduce the checks

From this directory, use Python 3.10 or newer in a virtual environment with assertions enabled.

```sh
python -m pip install sympy==1.14.0
python verify.py
```

The script checks the Pochhammer parameters, Jacobian numerator, winding counts, algebraic curve, differential identities and both cubic weights, including the $n=0$ endpoint. The paper gives the analytic and topological arguments.

A separate check uses rational intervals. For each series the script sums 32 terms exactly and proves $0<u_{n+1}/u_n<1/200$ for the summands $u_n$. The remaining sum is bounded by $200u_{32}/199$. Machin's formula and integer square roots bound the right-hand sides independently. Both sides agree through 60 decimal places.

To rebuild the paper, run XeLaTeX twice in this directory.

```sh
xelatex -halt-on-error n08-n09.tex
xelatex -halt-on-error n08-n09.tex
```
