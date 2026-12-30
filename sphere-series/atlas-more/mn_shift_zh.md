# 两个二十五阶公式的连续参数版

[第一组](mn_wz_zh.md)和[第二组](mn2_wz_zh.md)的 WZ 证书都允许把起点从 $(0,0)$ 移到 $(s,0)$。第一组的边界值可用 Dougall 求和计算，第二组可以用两个终止值计算。下面对两组都只用各自的差分恒等式。后一个证明在 $s=0$ 给出 Guillera 的 $1/16$ 级数，独立于[原稿所用的另一组参数](https://sites.math.rutgers.edu/~zeilberg/expmath/GuilleraSlides.pdf#page=31)。

记 $H_t=(1/2)_t=\Gamma(t+1/2)/\sqrt{\pi}$，$t!=\Gamma(1+t)$。按两篇证明的顺序给 $K,F,G$ 加下标 $1,2$。令

$$
 \widehat K_1=\frac{K_1}{(-1)^x}\cos\pi x,\qquad
 \widehat K_2=\frac{K_2}{(-1)^x}\cos 2\pi x\cos3\pi x,
$$

即把 $(-1)^x$ 直接换成后面的三角因子，$F,G$ 同样替换。两个因子在 $x\mapsto x+1$ 下均变号，故
$\Delta_y\widehat F_i=\Delta_x\widehat G_i$ 仍是亚纯恒等式。这里的 $G_i$ 是竖边。记

$$
 T_i(s)=\sum_{n\ge0}\widehat G_i(s,n).
$$

将证明

$$
 \boxed{T_1(s)=\frac2{\pi^2},\qquad
 T_2(s)=\frac{16}{\pi^2}(3\cos2\pi s-1).}                   \tag{1}
$$

第一式的原和限定在 $\Re s>0$。例如直接代入 $s=0$，第一组每条竖边都为零。移到斜线后才能在原点逐项取值。

## 第一组

在 $\sigma=\Re s>0$ 时，$\widehat K_1(s,n)=O_s(n^{-2-2\sigma})$。因此 $T_1$ 在右半平面全纯，$\widehat F_1(s,n)\to0$，$\widehat F_1(s,0)=0$。这里及下文 Gamma 函数的可去点均按极限取值。由差分式有 $T_1(s+1)=T_1(s)$，故可延拓为整函数。

说明一下竖条带上的增长。在 $1/4\le \sigma\le5/4$，置 $v=\Im s$。由 Stirling 公式，
$\cos\pi s\,H_{3s}/s!$ 至多按 $|v|$ 的多项式增长。对 $j=1,2$ 由贝塔积分，

$$
 \left|\frac{H_{n+js}}{(n+js)!}\right|\ll(n+1)^{-1/2}.
$$

对 $n\ge1$，有

$$
 \frac{|H_{n-s}|}{n!}\ll n^{-1/2-\sigma},\qquad
 \left|\frac{H_{n+3s}}{(n+4s)!}\right|
 \ll n^{-1/2-\sigma} e^{\pi |v|/2}.
$$

最后一个不等式中，先用贝塔积分把分子虚部 $3v$ 固定，再用

$$
 \frac{|\Gamma(d+3\mathrm i v)|}{|\Gamma(d+4\mathrm i v)|}
 =\prod_{j\ge0}\sqrt{\frac{(d+j)^2+16v^2}{(d+j)^2+9v^2}}
 \le\sqrt{\frac{\cosh 4\pi v}{\cosh 3\pi v}}
 \quad(d=n+1+4\sigma\ge1/2).
$$

这是将 $d$ 减小至 $1/2$ 后用反射公式。第零项由 $H_sH_{-s}\cos\pi s=1$ 单独估计。再乘上 $s(6s+4n+1)$ 后求和，得
$|T_1(s)|\ll (1+|v|)^C e^{\pi |v|/2}$。
把 Fourier 系数的积分路径向上或向下平移可知所有非零频率消失。在 $s=1/2$，只有首项留下，给出

$$
 T_1(1/2)=2\,\frac{H_1 H_{3/2}^2}{\Gamma(3/2)^2\,1!\,2!}=\frac2{\pi^2}.
$$

## 第二组

令 $d=2n+1,\ Q(n)=120n^2+34n+3$，写

$$
 g(s,n)=d^2Q(n)-4s^2(208n^2+134n+19)-32s^4,
$$

$$
 c_n(s)=\frac{H_{2n}H_n}{4^n n!}
 \frac{\prod_{j=1}^n\big[(j-1/2)^2-4s^2\big]\big[(j-1/2)^2-9s^2\big]}
 {\prod_{j=1}^n(j^2-s^2)\prod_{j=1}^{2n+1}(j^2-s^2)} .
$$

用反射公式消去两个余弦，得

$$
 T_2(s)=\left(\frac{\sin\pi s}{\pi s}\right)^2
            \sum_{n\ge0}c_n(s)g(s,n).                         \tag{2}
$$

每项都是整函数，因分母每个非零整数根至多二重。紧集上 $c_{n+1}/c_n$ 的递推因子一致趋于 $1/16$，故 $T_2$ 为偶整函数。$\widehat F_2(s,0)=0$ 且 $\widehat F_2(s,n)\to0$，由差分式知 $T_2$ 以 $1$ 为周期。

只须排除绝对值大于等于 $2$ 的频率。设 $|\Re s|\le1/2,\ |v|=|\Im s|\ge1$，令 $t=v^2/(n+1/2)^2$。直接对相邻项之比作估计，

$$
 \left|\frac{c_{n+1}}{c_n}\right|
 \le \left(\frac{n+2}{n+1/2}\right)^6
 \frac{(1+4t)(1+9t)}{(1+t)(4+t)^2}.
$$

事实上分子中的两个二次因子可各用 $(n+2)^2+j^2v^2$ 控制，$j=2,3$。分母的三个因子可分别用 $(n+1/2)^2+v^2$ 以及两份 $4(n+1/2)^2+v^2$ 从下方控制。最后的有理函数在 $t\ge0$ 时至多 $5/2$，在 $0\le t\le1/4$ 时至多 $13/32$。前面的六次幂累乘只产生多项式增长，分开 $n<2|v|$ 与其余项便得

$$
 |T_2(s)|\ll (1+|v|)^C \exp\big((2\pi+2\log(5/2))|v|\big).
$$

因 $2\pi+2\log(5/2)<4\pi$，同样平移 Fourier 积分，得 $T_2(s)=a+b\cos2\pi s$。取 $s=1/4,1/6$ 时 $c_n(s)$ 在 $n\ge1$ 均为零，故

$$
 a=T_2(1/4)=-16/\pi^2,\qquad a+b/2=T_2(1/6)=8/\pi^2 .
$$

这就证明了 (1)。特别地，

$$
 \boxed{\displaystyle\sum_{n\ge0} c_n(s)g(s,n)=
 32s^2\left(\frac1{\sin^2\pi s}-3\right).}                    \tag{3}
$$

## 斜向求和

取两篇中各自的允许方向 $(a,b)$。从 $(x,y)$ 到 $(x+a,y+b)$ 先上后右的边和除以起点核，记成 $R_i(x,y)$。这个有理函数与是否加帽无关。置

$$
 B_{i,n}(s)=\frac{\widehat K_i(an+s,bn)}{\widehat K_i(s,0)} .
$$

按 Gamma 递推，分子和分母中每个 $H_{u s+mn}$、$(u s+mn)!$ 分别产生 $(1/2+u s)_{mn}$、$(1+u s)_{mn}$，另含 $(-1)^{an}$ 及第二组的 $4^{-bn}$。这样 $B_{i,n}(s)$ 在 $s=0$ 邻域无须三角因子。两组连续恒等式是

$$
\boxed{\begin{aligned}
 \sum_{n\ge0} B_{1,n}(s)R_1(an+s,bn)
 &=\frac{2\Gamma(1+s)^2\Gamma(1+2s)\Gamma(1+4s)}
 {\pi^2 H_{2s} H_{3s}^2},\\
 \sum_{n\ge0} B_{2,n}(s)R_2(an+s,bn)
 &=32s^2\left(\frac1{\sin^2\pi s}-3\right).
\end{aligned}}                                                 \tag{4}
$$

从 $(s,0)$ 走 $N$ 段，改为先上至 $(s,bN)$ 后向右。第二组的横边总和由原稿的指数界趋于零。第一组先取 $0<\Re s<1/8$。对足够小的固定 $\delta>0$，在 $0\le j\le\delta y$ 上有

$$
 |\widehat K_1(s+j+1,y)/\widehat K_1(s+j,y)|\ll_s ((j+1)/y)^2,
 \qquad |F_1/K_1|\ll_s y^2 .
$$

因此这一端横边之和为 $O_s(y^{-2\Re s})$。余下的横边与第二组一样，平移固定的 $s$ 只使原稿的指数估计多一个多项式因子。用 (1) 并除以 $\widehat K_i(s,0)$ 即得 (4)。各段总和对 $s$ 在零点附近正规收敛，故第一式也延拓到 $s=0$。取 $(a,b)=(1,5),(1,4)$ 分别得到两个二十五阶有理点的参数版。

## 调和数伴随式

以 $H_n^{(r)}=\sum_{j=1}^n j^{-r}$ 记调和数，保留无上标的 $H_t$ 表示 $(1/2)_t$。对第二组的竖边，设

$$
 A_n=\frac{(1/2)_n^3(1/4,3/4)_n}{16^n(1)_n^5}.
$$

从 (3) 比较 $s^2$ 系数，得到

$$
\boxed{\displaystyle
 \sum_{n\ge0} A_n\left[
 Q(n)\big(14H_n^{(2)}-51H_{2n}^{(2)}\big)
 -\frac{356n+73}{2n+1}\right]=-\frac{256}{3}.}                \tag{5}
$$

更一般地，对每个 $r\ge1$，写

$$
 L_r=H_n^{(2r)}+H_{2n+1}^{(2r)}
 -(4^r+9^r)\left(4^r H_{2n}^{(2r)}-H_n^{(2r)}\right),\quad
 e_0=1,\qquad e_r=\frac1r\sum_{j=1}^r L_j e_{r-j}.
$$

由 $c_n(s)/c_n(0)=\exp(\sum_{j\ge1}L_j s^{2j}/j)$，对 $r\ge2$ 有

$$
 \sum_{n\ge0}A_n\left[
 Q(n)e_r-\frac{4(208n^2+134n+19)e_{r-1}+32e_{r-2}}{(2n+1)^2}
 \right]=\frac{64(2r-1)\zeta(2r)}{\pi^2}.
$$

这里使用了 $\pi^2/\sin^2\pi s=\sum_{j\in\mathbb Z}(s+j)^{-2}$。

第一组则含奇数点的 zeta 值。将 (4) 第一式右边除以 $2/\pi^2$ 后取对数，展开为

$$
 16s\log2+\sum_{j\ge2}\frac{(-1)^j\zeta(j)}j
 \left[2+2^j+4^j-(2^j-1)(2^j+2\cdot3^j)\right]s^j .
$$

所以 (4) 第一式左边的 $s^3$ 系数为

$$
 \frac2{\pi^2}\left(120\zeta(3)-\frac{176}3\pi^2\log2
                         +\frac{2048}3\log^3 2\right).
$$

[复核脚本](verify_mn_shift.py) 检查初值与系数化简，并独立按 Gamma 函数和边和在多个参数处作数值核对。周期性与增长界的证明见正文。
