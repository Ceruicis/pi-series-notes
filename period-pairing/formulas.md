# Twelve series from period pairing

[Reading guide](README.md) · [Nine series for $1/\pi^2$](nine-series.pdf) · [Gourevitch and Au](gourevitch-au/gourevitch-au.pdf) · [N08 and N09](sphere-degree/n08-n09.pdf)

Write $(a_1,\ldots,a_k)_n=\prod_i(a_i)_n$ and $(a)_n=\prod_{j=0}^{n-1}(a+j)$. Each weight $P(n)$ belongs only to the immediately preceding sum. The eleven series for $1/\pi^2$ are ordered by nonincreasing absolute geometric ratio.

## Series for $1/\pi^2$

### S1

$$
\sum_{n\ge0}\left(\frac{3^3\cdot 5^5}{2^{17}}\right)^n\frac{(1/5,1/3,2/5,3/5,2/3,4/5)_n}{(1)_n^5(3/2)_n}\bigl(6671n^3+5278n^2+1185n+90\bigr)=\frac{1920}{\pi^2}.
$$

[Proof, page 6](nine-series.pdf#page=6)

### M1.2

$$
\sum_{n\ge0}\left(\frac{27}{64}\right)^n\frac{(1/4,3/4)_n^3(1/3,2/3)_n}{(1)_n^5(3/2)_n^3}P(n)=\frac{384}{\pi^2}.
$$

$$
P(n)=9472n^5+17664n^4+12192n^3+3776n^2+513n+27.
$$

[Proof, page 4](nine-series.pdf#page=4)

### L2.1

$$
\sum_{n\ge0}\left(-\frac{2^{10}}{5^5}\right)^n\frac{(1/4,3/4)_n^4(1/2)_n}{(1)_n^5(9/10,11/10,13/10,17/10)_n}P(n)=\frac{210}{\pi^2}.
$$

$$
P(n)=22128n^5+32920n^4+17380n^3+4350n^2+540n+27.
$$

[Proof, page 5](nine-series.pdf#page=5)

### M1.1

$$
\sum_{n\ge0}\left(-\frac{1}{4}\right)^n\frac{(1/2)_n^5}{(1)_n^5}\bigl(20n^2+8n+1\bigr)=\frac{8}{\pi^2}.
$$

[Proof, page 4](nine-series.pdf#page=4)

### M2.1

$$
\sum_{n\ge0}(-1)^n\left(\frac34\right)^{6n}\frac{(1/6,1/3,1/2,2/3,5/6)_n}{(1)_n^5}\bigl(1930n^2+549n+45\bigr)=\frac{384}{\pi^2}.
$$

[Proof, page 4](nine-series.pdf#page=4)

### D1

$$
\sum_{n\ge0}\left(\frac{1}{16}\right)^n\frac{(1/2)_n^3(1/4,3/4)_n}{(1)_n^5}\bigl(120n^2+34n+3\bigr)=\frac{32}{\pi^2}.
$$

[Proof, page 10](nine-series.pdf#page=10)

### S3

$$
\sum_{n\ge0}\left(\frac35\right)^{6n}\frac{(1/6,1/3,1/2,2/3,5/6)_n}{(1)_n^5}\bigl(532n^2+126n+9\bigr)=\frac{375}{4\pi^2}.
$$

[Proof, page 7](nine-series.pdf#page=7)

### S7

$$
\sum_{n\ge0}\left(-\frac{1}{27}\right)^n\frac{(1/4,3/4)_n^3(1/2)_n}{(1)_n^5(4/3,5/3)_n}\bigl(7168n^4+8832n^3+3376n^2+492n+27\bigr)=\frac{256}{\pi^2}.
$$

[Proof, page 9](nine-series.pdf#page=9)

### W1.1

$$
\sum_{n\ge0}\left(\frac{1}{64}\right)^n\frac{(1/4,3/4)_n^3}{(1)_n^5(3/2)_n}\bigl(1344n^3+944n^2+156n+9\bigr)=\frac{64\sqrt{2}}{\pi^2}.
$$

[Proof, page 8](nine-series.pdf#page=8)

### N08

$$
\sum_{n\ge0}\left(\frac{7^7}{4\cdot13^7}\right)^n
\frac{(1/7,2/7,3/7,4/7,5/7,6/7)_n}{(1)_n^5(3/2)_n}
P(n)=\frac{199927}{\pi^2}.
$$

$$
P(n)=4043160n^3+2748768n^2+402864n+20160.
$$

[Proof by sphere degree and period pairing](sphere-degree/n08-n09.pdf) · [Checks](sphere-degree/verify.py)

### N09

$$
\sum_{n\ge0}\left(\frac{7^7}{4\cdot13^7}\right)^n
\frac{(1/14,3/14,5/14,9/14,11/14,13/14)_n}{(1)_n^5(3/2)_n}
P(n)=\frac{28561\sqrt{13}}{\pi^2}.
$$

$$
P(n)=4043160n^3+2564988n^2+294126n+10395.
$$

[Proof by sphere degree and period pairing](sphere-degree/n08-n09.pdf) · [Checks](sphere-degree/verify.py)

## Series for $1/\pi^3$

### G1

$$
\sum_{n=0}^{\infty}\left(\frac1{64}\right)^n
\frac{(1/2)_n^7}{(1)_n^7}
\bigl(168n^3+76n^2+14n+1\bigr)
=\frac{32}{\pi^3}.
$$

[Direct proof and three-parameter extension](gourevitch-au/gourevitch-au.pdf)
