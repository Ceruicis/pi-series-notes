# 一次 WZ 对的连续参数公式和两条边的差

沿用[一次 WZ 对](linear_pair_zh.md)的记号，改用 $(c)_z=\Gamma(c+z)/\Gamma(c)$。设 $a,b$ 为正整数，$1\le b/a<7+4\sqrt3$，$m=a+b,\ u=3a-b,\ v=3b-a$。把从 $(X,Y)$ 走到 $(X+a,Y+b)$ 的边和除以起点的核，所得有理函数记为 $R_{a,b}(X,Y)$，按原稿 (1)、(5) 逐步相加即可。比如

$$
R_{1,1}(X,Y)=\frac{72h^3+384hXY+156h^2+320XY+78h+9}{128(h+1)},\qquad h=X+Y.
$$

**带参数求值。** 下面的恒等式在 $t=0$ 附近成立，并可按亚纯函数延拓。

$$
\boxed{\displaystyle
\sum_{n\ge0}
\frac{(\tfrac12+t)_{mn}(\tfrac12+3t)_{un}(\tfrac12-t)_{vn}}
{(1+t)_{mn}(1+t)_{an}^2(1)_{bn}^2}
\left(-\frac1{32}\right)^{mn}
 R_{a,b}(an+t,bn)
=\frac{32^t\Gamma(1+t)^3}{\sqrt2\,\pi^2(\tfrac12)_{3t}}.}
\tag{1}
$$

$t=0$ 给出原来的全部方向。还有一条由两条边的差给出的公式

$$
\boxed{\displaystyle
\sum_{j\ge0}
\frac{(\tfrac12+t,\tfrac16-\tfrac t3,\tfrac12-\tfrac t3,\tfrac56-\tfrac t3)_j}
{(1)_j^2(1+t,\tfrac32-3t)_j}
\left(\frac{27}{32}\right)^j(10j+2t+1)
=\frac{\sqrt2\,32^t\cos(\pi t)\Gamma(1+t)(\tfrac32)_{-3t}}{\Gamma(1-t)^2}.}
\tag{2}
$$

这里没有使用任何关于这些特殊值的先验公式。关键在于平移格点以后，靠近极大点的 Gamma 因子经反射多出一个余割型因子。

## 证明

在平移后的格点 $(X,Y)=(i+s,j+t)$，将核中的 $(-1/32)^{X+Y}$ 改写为 $(-1)^{i+j}32^{-X-Y}$，其余照旧，记相应横边为 $F(X,Y)$，竖边为 $F(Y,X)$。方格恒等式原封不动。先取实数 $|s|,|t|<1/16$。

从 $(s,t)$ 先水平后竖直走到 $(aN+s,bN+t)$。第一段趋于

$$
 H(s,t)=\sum_{j\ge0} F(j+s,t)
$$

（相邻项比值趋于 $27/32$，零边单独处理）。第二段有

$$
 \lim_{N\to\infty}\sum_{k=0}^{bN-1} F(k+t,aN+s)
 =\frac{\sec\big(\pi(3t-s)\big)}{\sqrt2\,\pi^2}.
 \tag{3}
$$

确实，以 $X=aN$、$\sigma=k/X$ 计，原稿 (7) 的指数函数 $B(\sigma)$ 不变，固定平移至多引入 $X$ 的有界次幂。负下标用
$(1/2)_{-z}=1/((1/2)_z\cos\pi z)$ 处理，余弦的绝对值一致远离零。故 $\alpha=7-4\sqrt3$ 的任一小邻域外仍指数衰减。在邻域内用 $\Gamma(x+c)/\Gamma(x)\sim x^c$，平移项除以未平移项一致为

$$
\sec\big(\pi(3t-s)\big)
\left(\frac{(3-\sigma)^3}{32(1-3\sigma)}\right)^s
\left(\frac{(1-3\sigma)^3}{32(3-\sigma)\sigma^2}\right)^t
(1+O(X^{-1})).
$$

在 $\sigma=\alpha$ 两个括号都等于 $1$，从原稿的高斯极限即得 (3)。

取 $(s,t)=(t,0)$，则 $H(t,0)=0$。沿斜向分段走到同一终点，总和就是 (1) 左边乘起点的核

$$
32^{-t}\frac{(1/2)_t(1/2)_{3t}(1/2)_{-t}}{\Gamma(1+t)^3}
=\frac{32^{-t}(1/2)_{3t}}{\Gamma(1+t)^3\cos\pi t}.
$$

除去该核即得 (1)。

再从 $(0,t)$ 走到 $(N,N+t)$，按先横后竖和先竖后横的次序分别取极限，得到

$$
 H(0,t)=\frac{\sec\pi t-\sec3\pi t}{\sqrt2\,\pi^2}.
$$

另一边，由三倍公式，$H(0,t)$ 等于 (2) 左边乘以

$$
 \frac{32^{-t}(1/2)_{3t}\,t^2}
 {(3t-1/2)\Gamma(1+t)^3\cos\pi t}.
$$

用 $\cos 3x-\cos x=-4\sin^2x\cos x$ 及 Gamma 反射公式化简，即得 (2)。$t=0$ 取极限，两式在极点以外局部正规收敛，因此可逐项求导。

## 一个例子和任意阶的生成式

令

$$
 w_n=\frac{(1/4,3/4)_n^3}{64^n(1)_n^5(3/2)_n},\qquad
 P(n)=1344n^3+944n^2+156n+9.
$$

将 (1) 在 $a=b=1$ 时微分，得到

$$
 \sum_{n\ge0}w_n\left[
 P(n)\left(6H_{4n}-4H_{2n}-2H_n-\frac1{2n+1}\right)
 +2016n^2+944n+78\right]=\frac{704\sqrt2\log2}{\pi^2}.
$$

更一般地，写 $H_n^{(r)}=\sum_{j=1}^n j^{-r}$，并令

$$
\begin{aligned}
L_r(n)&=(1+3^r+(-1)^r)(2^r H_{4n}^{(r)}-H_{2n}^{(r)})
-H_{2n}^{(r)}-2H_n^{(r)}-(2n+1)^{-r},\\
P_n(t)&=P(n)+(2016n^2+944n+78)t+(816n+156)t^2+72t^3.
\end{aligned}
$$

(1) 在原点的展开就是

$$
\sum_{n\ge0}w_n P_n(t)
\exp\left(\sum_{r\ge1}\frac{(-1)^{r-1}L_r(n)}r t^r\right)
=\frac{64\sqrt2}{\pi^2}\exp\left(
11t\log2+\sum_{r\ge2}\frac{(-1)^r[3-3^r(2^r-1)]\zeta(r)}r t^r\right).
$$

例如二阶导数在右边引入 $(11\log 2)^2-4\pi^2$，三阶导数引入
$(11\log 2)^3-12\pi^2(11\log2)+372\zeta(3)$。另取 (2) 的常数项得

$$
 \sum_{j\ge0}\frac{(1/6,1/2,1/2,5/6)_j}{(1)_j^3(3/2)_j}
 \left(\frac{27}{32}\right)^j(10j+1)=\sqrt2 .
$$

[数值及系数核验程序](verify_linear_shift.py)分别检查了正、零、负 $u$ 的斜向求值、横向求值及前四阶调和系数。
