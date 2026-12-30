# 猜想 A 的证明

写 $d=3-2\sqrt2$，$\delta=d^2$，$\kappa=d^4/4$，$q=-d^4/27$。记 $(a,b)_n=(a)_n(b)_n$，$P(n)=\sum_{j=0}^4(a_j+b_j\sqrt2)n^j$，其中

|$j$|$a_j$|$b_j$|
|---:|---:|---:|
|0|-585|432|
|1|-7860|6024|
|2|-37584|31008|
|3|-75904|67200|
|4|-54272|50176|

**定理**　[图谱](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/A)中的 A 式成立，即

$$
\boxed{\displaystyle
 S=\sum_{n=0}^{\infty}
 \frac{(1/4,3/4)_n^3(1/2)_n}{(1)_n^5(4/3,5/3)_n}
 \left(-\frac{(\sqrt2-1)^8}{27}\right)^nP(n)
 =\frac{256}{\pi^2}.}
$$

证明的关键是让三个关于 $v$ 的因子同时配成平方。最后只需判断一个整数。有限的多项式运算由[自包含脚本](a6proof.py)给出，另附[有理差分证书](A_certificate.json)。安装 Python 和 `python-flint` 后运行 `python a6proof.py` 即可从曲面复算。

## 一、把系数写成常数项

令 $H_j=(1/2)_j$，负指标按递推延拓，故 $H_{-j}=(-1)^j/H_j$。把两个下参数各减一。由倍乘公式，

$$
 B_n=\frac{(1/4,3/4)_n^3(1/2)_n}{(1)_n^5(1/3,2/3)_n}q^n
    =(-\kappa)^n\frac{H_n^3 H_{2n}^3}{(n!)^2((2n)!)^2(3n)!},
 \qquad S=\sum_{n\ge0}B_n\frac{P(n)}{h(n)},\quad
 h(n)=\frac{(3n+1)(3n+2)}2.                                      \tag{1}
$$

取四个变量 $U,Y,v,s$，置

$$
 X=\frac{\kappa(1-s)}{s^3 Y U^2 v^2},\qquad
 \mathcal B=(1-X)(1-Y)(1-U)(1-v)(1-s).
$$

展开 $\mathcal B^{-1/2}$，一旦选中 $X^n$，其余四个因子就须分别给出 $Y^n,U^{2n},v^{2n},s^{3n}$ 才有常数项。最后一次取系数用到

$$
 [s^{3n}](1-s)^{n-1/2}=\frac{(-1)^nH_n H_{2n}}{(3n)!}.
$$

这样就得到 (1) 的 $B_n$。为了找配方，改用

$$
 u=U(1-v),\qquad b=YU^2,\qquad p=-\frac{sv}{1-s},\qquad \ell=1-v.
$$

写 $L=p^2bu(p-v)$，直接通分得到

$$
 L^2\mathcal B=\mathcal D(u,b)
 =-p b(p-v)\big[p^3bv+\kappa(p-v)^2\big](u^2-b\ell^2)(\ell-u). \tag{2}
$$

## 二、配平方与三重覆盖

先把 $p$ 看成参数。为使方括号成为一次式的平方，令

$$
 b_0=\frac{w}{p^2}\big[\delta(p-v)+pwv\big],\qquad
 A=\frac{\delta}{2}(p-v)+pwv.
$$

于是 $p^3b_0 v+\kappa(p-v)^2=A^2$。再让 $\ell-u_0$ 与 $b_0$ 成比例，且 $u_0^2-b_0\ell^2$ 在 $v=p$ 处为零。因 $b_0(p)=w^2$，可取

$$
 \ell-u_0=\frac{(1+w)(1-p)}{w^2}\,b_0 .
$$

现在 $(u_0^2-b_0\ell^2)/(v-p)$ 关于 $v$ 至多二次。其判别式含有因子

$$
 4p^2w^2-(1+w)^2[pw-\delta(1-p)].
$$

令它为零，记 $R=w/(1+w)$，即

$$
 4p^2R^2=pw-\delta(1-p).                                       \tag{3}
$$

用 (3) 消去分母中的 $w$，上面的选择等价于

$$
 u_0=R[(3-w)\ell-4(1-p)],\qquad
 b_0=\frac{\delta w\ell}{p}+4vwR^2.
$$

此时令 $T_0=4(1-p)+(w-1)\ell$，直接展开即得

$$
 (1-p)(u_0^2-b_0\ell^2)=-(p-v)R^2T_0^2,\qquad
 w^2(\ell-u_0)=(1+w)(1-p)b_0 .
$$

代回 (2) 只剩一个平方根，

$$
 \mathcal D(u_0,b_0)=\frac p{1+w}\,[b_0(p-v)A T_0]^2 .
$$

这一步决定了二次无理数的来源。置 $m^2=4p/(1+w)$，则 (3) 化为

$$
 (wm^2-2d)^2=\big[(w+1)(w+d^2)-4dw\big]m^2 .
$$

要使方括号等于 $(w+d)^2$，只需 $1+d^2=6d$。取小根 $d=3-2\sqrt2$，再取 $wm^2-2d=(w+d)m$ 这一支，就得到

$$
 w=\frac{d(m+2)}{m(m-1)},\qquad
 f(m,p)=m^3+(d-1)m^2+(2d-4p)m+4p=0.                         \tag{4}
$$

因此只要沿 $p$ 的三重覆盖工作，便有

$$
 Q=\tfrac12 m b_0(p-v)A T_0,\qquad
 \mathcal D(u_0,b_0)=Q^2 .
$$

以下各式都可在 $f=0$ 上将 $m$ 的次数降到三以下。由于 $f(0,p)=4p,\ f(1,p)=3d$，取 $p\ne0$ 即可。尤其 $w=4p/m^2-1$，$R=1-m^2/(4p)$，只须允许 $p$ 的负幂。

把平方从曲面 $u=u_0,\ b=b_0$ 延拓到四个变量。令

$$
\begin{aligned}
 F&=u-u_0, & M&=\frac{\mathcal D(u,b)-\mathcal D(u_0,b)}{u-u_0},\\
 G&=b-b_0, & N&=\frac{\mathcal D(u_0,b)-\mathcal D(u_0,b_0)}{b-b_0}.
\end{aligned}
$$

右边是多项式的差商，在分母为零处按多项式取值。至此得到

$$
 \boxed{FM+GN+Q^2=L^2\mathcal B.}                               \tag{5}
$$

## 三、积分的整数倍

按 $U,Y,v,p$ 的次序让四个变量走正向圆周，前三个半径均为 $1/2$，最后一个半径取在 $1/6$ 附近，避开 (4) 的有限个分支值的模。这样的选择存在，因为 $f(m,0)$ 无重根。在 $|p|=1/6$ 时，$s=p/(p-v)$ 满足

$$
 1/4\le |s|\le1/2,\qquad
 |X|\le 32\cdot64\cdot(3/2)\kappa<1
$$

（$\kappa<1/4096$），稍改半径仍有 $|X|,|s|<1$。因此 $\sqrt{\mathcal B}$ 可逐因子用原点的二项式分支，所有展开在环面上一致绝对收敛。将取向拉回到三重覆盖，全程取三张的总和。

令 $\mathbf f=(F,M,G,N,Q)^{\mathsf T}$。线性变换 $C$ 把前两对坐标各自从 $(a,b)$ 变为 $((a+b)/2,(a-b)/(2\mathrm i))$，保持最后一项。由 (5)，

$$
 Z=\frac{C\mathbf f}{L\sqrt{\mathcal B}},\qquad \sum_{\nu=1}^5Z_\nu^2=1 .
$$

在这个复二次曲面上取闭的全纯顶次形式
$\Omega_Z(e_1,\ldots,e_4)=\det(Z,e_1,\ldots,e_4)$。写 $Z=\xi+\mathrm i\eta$，则 $\xi\cdot\eta=0$ 且 $|\xi|^2=1+|\eta|^2$。令 $\tau$ 从 $1$ 变到 $0$，

$$
 \sqrt{1+\tau^2|\eta|^2}\,\frac{\xi}{|\xi|}+\mathrm i\tau\eta
$$

将 $Z$ 变形到实球面，积分保持不变。$\Omega$ 在 $S^4$ 上就是标准体积形式。若实映射的总映射度为 $D_*\in\mathbb Z$，则积分为 $8\pi^2D_*/3$。

用 $D_z=z\partial_z$，其中 $D_p$ 沿 (4) 求导，固定 $u,b,v$。记

$$
 J=\det(\mathbf f,D_u\mathbf f,D_b\mathbf f,D_v\mathbf f,D_p\mathbf f).
$$

对归一化分母求导只会给其他列加上第一列的倍数。又 $\det C=-1/4$，从 $(U,Y,v,p)$ 到 $(u,b,v,p)$ 的对数雅可比行列式为 $1$。令 $\langle\cdot\rangle$ 为四个圆周的归一化角平均，$\operatorname{Tr}$ 表示对三根求和。除以 $(2\pi)^4$ 得

$$
 \frac{D_*}{6\pi^2}
 =-\frac14\left\langle\frac{\operatorname{Tr} J}{L^5\mathcal B^{5/2}}\right\rangle . \tag{6}
$$

## 四、从行列式提取权重

这里可完全免去求三次方程的根。在 $J$ 的末列将 $D_p$ 换成

$$
 f_m\,p\partial_p+4p(m-1)\partial_m ,
$$

其中 $\partial_p$ 固定 $m$。所得行列式等于 $f_m J$。对它除以首一三次式 $f$，余式的 $m^2$ 系数就是 $\operatorname{Tr}J$。这是三点 Lagrange 插值的最高次系数公式。

写

$$
 \frac{\operatorname{Tr}J}{p^{10}u^5b^5}
 =\sum c_{atlk}p^a v^t u^l b^k.
$$

对每项还需乘 $(p-v)^{-5}$。固定 $v$ 后，$p$ 圆周在 $s$ 平面绕 $0$ 一周，且 $dp/p=ds/[s(1-s)]$。所以角平均换成取 $U,Y,v,s$ 的常数项时，每个单项式连同测度变为

$$
 (-1)^{a+1}s^a(1-s)^{4-a}v^{t+a-5}(1-v)^l U^{l+2k}Y^k .
$$

在 $\mathcal B^{-5/2}$ 中先选出 $X^n$，则 $Y,U,v,s$ 所需的次数依次为

$$
 n-k,\qquad 2n-l-2k,\qquad 2n+5-a-t,\qquad 3n-a .
$$

用 $(5/2)_j=4H_{j+2}/3$ 和

$$
 [s^{3n-a}](1-s)^{n+3/2-a}
 =\frac{(-1)^{n+2-a} H_{2n-2} H_{n+2-a}}{(3n-a)!}
$$

便得到 $\langle\operatorname{Tr}J/(L^5\mathcal B^{5/2})\rangle=\sum_{n\ge0}B_nT(n)$，其中

$$
\begin{aligned}
 B_nT(n)={}&-\frac{64} {27}(-\kappa)^n
 \sum_{a,t,l,k}\frac{c_{atlk}}{H_{2-l}}\\
 &{}\cdot
 \frac{H_{n+2}H_{n+2-k}H_{2n+2-l-2k}H_{2n+7-a-t-l}H_{2n-2}H_{n+2-a}}
 {n!(n-k)!(2n-l-2k)!(2n+5-a-t)!(3n-a)!}.
\end{aligned}                                                     \tag{7}
$$

负阶乘的倒数按零计。除以 (1) 的 $B_n$ 后，上式全是整数步长的移位商，因而 $T(n)$ 为有理函数。这一约定与移位商一致，例如 $(2n)!/(2n-j)!$ 在 $0\le 2n<j$ 时为零。

最后的代数恒等式为

$$
 \boxed{\displaystyle T(n)+\frac{P(n)}{192h(n)}
 =q\frac{(n+1/4)^3(n+3/4)^3(n+1/2)}
          {(n+1)^5(n+1/3)(n+2/3)}\,R_1(n+1)-R_1(n).}             \tag{8}
$$

为使这一步可复核，[证书](A_certificate.json)按升幂列出 $T,R_1$ 在 $\mathbb Q(\sqrt2)$ 上的分子、分母。它们的次数分别为 $(42,34)$ 和 $(36,28)$。也可从 (7) 直接重建。设 $D$ 是 $T$ 的首一既约公分母。从 $R_1(0)=0$ 开始用 (8) 算到 $n=42$ 的函数值，对 $DR_1$ 作次数至多 $42$ 的插值，再将 (8) 清分母。两项有理系数多项式的余项均为零。这个核验与插值猜测无关。[脚本](a6proof.py)同时核验两个分母在非负整数上无零点。

将 (8) 乘以 $B_n$ 求和，因 $|q|<1$，末项趋零。结合 (6) 得

$$
 S=\frac{128D_*}{\pi^2}.
$$

只需很粗的界就能确定这个整数。所有权重系数均为正，$25<P(0)<26$，$P(1)<43000$，$|q|<1/20000$。从 $n=1$ 起，$P(n+1)/P(n)\le16$，而原 Pochhammer 商的相邻项比小于 $1$。故交错估计给出

$$
 22<25-\frac{43000}{20000}< S <26.
$$

由 $9<\pi^2<10$ 知 $1<D_*<3$，所以 $D_*=2$，定理得证。
