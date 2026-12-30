# E± 的四维球面证明

取 $\sigma=\pm1,\ \epsilon=\sigma\sqrt2,\ w=1+\epsilon$，并记

$$
 C=-\sigma\cdot3092376453120,\qquad
 \kappa=\frac{w^4}{16},\qquad q=\frac{2^{20}\,3^3 w^4}{5^5\,7^7}.
$$

令 $\Phi_d=\{j/d:1\le j<d,\ \gcd(j,d)=1\}$，用 $\sqcup$ 表示保留重数的并。写

$$
 A=\Phi_4\sqcup\Phi_8\sqcup\Phi_{12}\sqcup\Phi_{16},\qquad
 U=\Phi_2\sqcup\Phi_3\sqcup\Phi_5\sqcup\Phi_7 .
$$

**定理。** [图谱](https://ceruicis.github.io/reciprocal-of-pi-atlas/) 中的 E+、E− 成立。即对文末所列的 $P(n)=\sum_{j=0}^{15}(a_j+\epsilon b_j)n^j$，

$$
 \boxed{\displaystyle S=\sum_{n\ge0}
 \frac{\prod_{\alpha\in A}(\alpha)_n}{(1)_n^5\prod_{\beta\in U}(1+\beta)_n}
 q^n P(n)=\frac C{\pi^2}.}
$$

本证明从曲面恢复系数。[曲面与行列式](emodel.py)、[提取系数及核验](eproof.py)、[有理差分证书](E_certificate.json) 可独立复算。所用软件为 Python 和 python-flint，命令为 `python eproof.py --export`。

## 1. 把核写成三个常数项和一个矩

写 $H_j=(1/2)_j$，负指标由递推延拓。把 $1+U$ 降为 $U$，倍乘公式给出

$$
 B_n=\frac{(A)_n q^n}{(1)_n^5 (U)_n}
 =\kappa^n \frac{H_{4n}H_{7n}H_{6n}H_{8n}}
 {H_n(n!)^2(3n)!(5n)!(14n)!}.                                 \tag{1}
$$

这里 $(A)_n=\prod_{\alpha\in A}(\alpha)_n$。$H_{7n}/H_n=(n+1/2)_{6n}$ 适合从 $(1-X-Y)^{-n-1/2}$ 取 $X^n Y^{5n}$，$H_{4n}$ 则从 $(1-x-y)^{-1/2}$ 取 $x^n y^{3n}$。故令

$$
\begin{gathered}
 s=t(1-t),\qquad Z=1-X-Y,\qquad H=\frac{4\kappa s}{Xd^2},\\
 y=\frac{(1-t)^2H}Y,\qquad x=\frac{\kappa t^6(1-t)^2}{X ZY^2 H^3},
 \qquad \mathcal B=s Z(1-x-y).
\end{gathered}                                                     \tag{2}
$$

这里 $d$ 是第三个圆周变量。$x,y$ 关于 $d$ 的次数为 $6,-2$，且

$$
 xy^3=\frac{\kappa t^6(1-t)^8}{X Y^5 Z}.
$$

因此 $d$ 的常数项筛出所需的指数对，剩下 $t^{6n}(1-t)^{8n}$ 的反正弦矩给出 $H_{6n}H_{8n}/(14n)!$。

## 2. 寻找能配平方的曲面

以下是找到曲面的关键一步。为使两个线性因子 $1-X-Y$ 和 $1-x-y$ 同时参与，先设

$$
 g=\frac{Z-t^2}{s},\quad k=\frac{H(Y-(1-t)^2)}s,\quad
 W=YH=(1-t)^2H+sk,\qquad R=t+(1-t)g.
$$

则 $Z=tR$，又

$$
 \xi=(g-2)H+k=-\frac{XH}s=-\frac{4\kappa}{d^2}.
$$

注意 $H$ 是单独的变量，与带下标的 $H_j$ 不同。由 (2)，

$$
 -\left(\frac{2W}s\right)^2\mathcal B
    =d^2t^4-4RW\{(1-t)H(1-H)+tk\}.                             \tag{3}
$$

若先取 $H=1+gk$，则大括号变成 $k[t-g(1-t)H]$，并且

$$
 R[t-g(1-t)H]=t^2-g^2W.
$$

这时只要再取 $k=g^2d^2$，(3) 就成为 $d^2(2g^2W-t^2)^2$。

两个条件合起来给出 $G=H-1-g^3d^2=0$。代入 $\xi=-4\kappa/d^2$ 后还要求

$$
 g^2(g-1)^2d^4+(g-2)d^2+4\kappa=0 .
$$

要把它分成 $d\mapsto-d$ 互换的两支，可以设

$$
 F=g(g-1)d^2+(a g-b)d+e,\qquad \bar F=F(-d).
$$

比较 $F\bar F$ 的系数，得到 $b^2=2,\ e=a^2/2,\ 2ab-a^2=1,\ e^2=4\kappa$。取 $b=\epsilon,\ a=1+\epsilon$，便恢复 $\kappa=w^4/16$。以下取

$$
 F=g(g-1)d^2+(wg-\epsilon)d+w^2/2 .
$$

要将平方延拓到全空间，置

$$
 \begin{aligned}
 L&=t^2+sgH,& Q_0&=d(2g^2W-t^2),\\
 M&=4W\bar F L/d^2,&
 Y_0&=4W[(1-t)RH+skg+(g-2)L].
 \end{aligned}
$$

记 $P_0=k-g^2d^2$。由 $X+Y+Z=1$，

$$
 F\bar F=-d^2[P_0+(g-2)G],\qquad H-1-gk=G-gP_0 .
$$

将 (3) 减去 $Q_0^2$ 再除以 $4W$，得到
$[(1-t)RH+skg]G-LP_0$，因而

$$
 \boxed{FM+GY_0+Q_0^2=-T^2\mathcal B,\qquad T=2W/s.}             \tag{4}
$$

## 3. 映射度

令 $t$ 贴近 $[0,1]$ 沿顺时针闭曲线 $\gamma$ 绕行，$\sqrt{s}$ 取上岸为正的分支。对整数 $j,k$，

$$
 \frac1{2\pi}\int_\gamma \frac{t^j(1-t)^k}{\sqrt{s}}\,dt
  =\frac{H_jH_k}{(j+k)!}.                                      \tag{5}
$$

这可将轮廓放大到无穷远，由 $\sqrt{s}\sim-\mathrm i t$ 得左端为 $(-1)^k[z^{j+k}](1-z)^{k-1/2}$。负阶乘的倒数取零。

取正向圆周 $|X|=1/7,\ |Y|=5/7$，于是 $|Z|\ge 1/7$。令 $d$ 沿正向圆周，半径由 $|y|=3|x|$ 唯一确定，且随 $X,Y,t$ 光滑变化。于是

$$
 (|x|+|y|)^4\le
 \frac{4^4\,7^7}{3^3\,5^5}\kappa |t^6(1-t)^8|.
$$

右边在 $[0,1]$ 的最大值为 $q<1$。因此可以取 $|x|+|y|<1$，使 $\sqrt Z$ 及 $\sqrt{1-x-y}$ 都取从原点出发的二项式分支，所有展开在环面上一致绝对收敛。

按 $X,Y,d,t$ 的次序定向。令 $\mathbf f=(F,M,G,Y_0,Q_0)^{\mathsf T}$。以线性变换 $L_0$ 将两对坐标分别从 $(a,b)$ 变为 $((a+b)/2,(a-b)/(2\mathrm i))$，保留末坐标。由 (4)，

$$
 \mathbf z=\frac{L_0\mathbf f}{\mathrm i T\sqrt{\mathcal B}},
 \qquad \sum_{j=1}^5 z_j^2=1 .
$$

在这个复二次曲面上取全纯顶次形式 $\Omega$，其在四个切向量上的值是由 $\mathbf z$ 和这四个向量按列组成的行列式。此形式闭，在 $S^4$ 上为标准体积形式。写 $\mathbf z=\xi_0+\mathrm i\eta_0$，则 $\xi_0\cdot\eta_0=0,\ |\xi_0|^2=1+|\eta_0|^2$。沿
$\sqrt{1+\tau^2|\eta_0|^2}\,\xi_0/|\xi_0|+\mathrm i\tau\eta_0$，$1\ge\tau\ge0$，变形到实球面。由 Stokes 定理，积分等于 $\xi_0/|\xi_0|$ 的映射度 $d_*\in\mathbb Z$ 乘 $8\pi^2/3$。

为缩短行列式，先把 $\mathbf f$ 以 $g,H,d,t$ 表示，记

$$
 \mathbf f_0=d^4\mathbf f,\qquad
 \mathcal J=\det(\mathbf f_0,\partial_g\mathbf f_0,
     H\partial_H\mathbf f_0,d\partial_d\mathbf f_0,\partial_t\mathbf f_0).
$$

由 (2)，$dg\wedge d\log H\wedge d\log d\wedge dt$ 相对于 $d\log X\wedge d\log Y\wedge d\log d\wedge dt$ 的系数是 $-Y/s$。标量因子的导数只给其他列加上第一列的倍数。$d$ 的半径微分在外积中消失。记 $\langle\cdot\rangle$ 为三个角平均再作 $\int_\gamma dt/(2\pi)$。因 $\det L_0=-1/4$ 且 $\mathrm i^3/\mathrm i^5=-1$，

$$
 \frac{d_*}{6\pi^2}=\frac1{(2\pi)^4}\int\mathbf z^*\Omega
 =\frac14\left\langle
    \frac{-Y\,\mathcal J}{s\,d^{20} T^5\mathcal B^{5/2}}\right\rangle .
                                                                    \tag{6}
$$

## 4. 常数项与差分证书

把 (6) 中的角括号写成 $\sum B_n T_0(n)$。为明确给出 $T_0$，考虑 $\mathcal J$ 的一项 $p\,g^aH^b d^k t^\ell$。在 $g^a=(Z-t^2)^a/s^a$ 中取 $Z^j$，在 $(1-x-y)^{-5/2}$ 中取 $x^n y^{3n+\nu}$。由 (2)，$d$ 的常数项要求 $k$ 为偶数，且

$$
 \nu=k/2-5-b.
$$

此时恰需从 $Z^{-n-5/2+j}$ 取 $X^{n+\nu+b-5}Y^{5n+\nu+4}$。由二项式展开及 (5)，置

$$
 x_0=\ell+a-2j+b-3+\nu,\qquad y_0=b-a-3+3\nu ,
$$

则这一项对 $T_0(n)$ 的贡献是

$$
\begin{aligned}
 -\frac{p}{24}(-1)^{a-j}\binom aj(4\kappa)^{b-5+\nu}
 &\frac{(4n+1/2)_{\nu+2}(7n+1/2)_{2\nu+b+1-j}
             (6n+1/2)_{x_0}(8n+1/2)_{y_0}}
  {(n+1/2)_{2-j}(3n+1)_\nu(n+1)_{\nu+b-5}
             (5n+1)_{\nu+4}(14n+1)_{x_0+y_0}}.
\end{aligned}                                                       \tag{7}
$$

这里已用 $(5/2)_j=4H_{j+2}/3$。对所有偶数 $k$ 的项及 $0\le j\le a$ 求和，得到 $T_0$。分母负指标按 $1/(b)_{-j}=(b-j)_j$ 处理，恰好把初始不合法的指数置零。

记 $V(n)=\prod_{\beta\in U}(n+\beta)$，$\rho(n)=B_{n+1}/B_n$。所需的精确化简是

$$
 \boxed{T_0(n)=-\frac{4}{3\cdot3092376453120}
              \frac{V(0)P(n)}{V(n)}
       +\rho(n)R_0(n+1)-R_0(n).}                                \tag{8}
$$

这里 $R_0(0)=0$。以下说明怎样只由 (7) 求出两个未知多项式。

1. 展开行列式，把有理部分及 $\sqrt2$ 部分分开计数，共 $4648$ 项。合并 (7)，写成 $T_0=A_0/D_0$，取 $D_0$ 为首一有理系数多项式，分子及分母次数分别是 $48,46$。
2. 令 $R_0=N_0/D_0$，$N_0(0)=0,\ \deg N_0\le48$。将 (8) 第一项改写成 $W_0(n)/V(n)$，仅要求 $\deg W_0<18$。乘上 $(n+1)^5 V(n)D_0(n)D_0(n+1)$ 后比较系数。分离有理部分及 $\sqrt2$ 部分，得到 $230\times132$ 的线性系统，秩 $132$。唯一解给出的 $W_0$ 恰为 (8) 中的 $15$ 次分子。
3. 将解代回清去分母，残差的全部系数都为零。约分后 $R_0$ 的分子、分母次数为 $24,22$，分母的根均不在 $\mathbb Z_{\ge0}$ 中。$\sigma=-1$ 的代数验证由共轭得到。

[核验程序](eproof.py) 中的系数表只在解出系统后使用。生成的 [JSON](E_certificate.json) 将每个多项式按升幂储存，分子的两行依次为有理部分和 $\epsilon$ 的系数。

## 5. 定出整数

因 $0<q<1$，$B_n R_0(n)\to0$。将 (8) 乘 $B_n$ 后求和，再用 $(U)_n/(1+U)_n=V(0)/V(n)$。由 (6) 得

$$
 d_*=-\frac{2\pi^2}{3092376453120} S=2\sigma\pi^2\frac SC.
$$

写 $S/C=\sum a_n$，则 $a_n>0$，因为 $P/C$ 的各系数都为正。按幂展开

$$
 \frac{2(n+1)^5 V(n+1)P(n)-5q\prod_{\alpha\in A}(n+\alpha)P(n+1)}C
$$

所得 $34$ 个系数也都为正。故 $a_{n+1}/a_n<2/5$，由头两项即可得到

$$
 \frac7{100}<a_0<\frac SC<a_0+\frac53a_1<\frac{12}{100}.
$$

所有符号比较在 $\mathbb Q(\sqrt2)$ 中用平方核对。由 $3<\pi<22/7$ 即得 $1<\sigma d_*<3$，从而 $d_*=2\sigma$，两式得证。

## 权重系数

|$j$|$a_j$|$b_j$|
|---:|---:|---:|
|0|35118208125|-196661965500|
|1|3396213651600|-13908921018300|
|2|130162201946640|-425537917493760|
|3|2552276409131520|-7318390882863168|
|4|30108653272896000|-79759023306845184|
|5|234691183705689088|-590829512430325760|
|6|1278247322864115712|-3107947468421025792|
|7|5031135607891443712|-11930304959055364096|
|8|14585096166209617920|-33939709811932594176|
|9|31387339467582603264|-71970603491523035136|
|10|50027018919714226176|-113358994959473049600|
|11|58260479171473965056|-130735209030992527360|
|12|48162950064090644480|-107202957585835622400|
|13|26760645299350274048|-59161826400816594944|
|14|8957858566291587072|-19692148588604817408|
|15|1364594043610202112|-2985910048565231616|
