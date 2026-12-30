# 五阶超几何函数的二重分歧与四条有限和公式

《奇素数赋值条件与代数无理收敛比下的 $1/\pi^2$ 级数》附录列出四个待证等式。下面证明这四式及其实际收敛比。前两个等式各有一个整数参数，后两个等式共用一列整数。这里的系数是有限和，和图谱主表所要求的单个 Pochhammer 商有区别。

设 $C_k=\binom{2k}{k}$，对 $X(0)=0$ 的多项式定义

$$
 D_n(X)=\sum_{k=0}^{n}1024^{n-k}C_k^5[t^n]X(t)^k.
$$

**二项式变换。** 对每个整数 $m\ge2$，令

$$
 A_n(m)=\sum_{k=0}^n(-256)^{n-k}\binom nk\binom{mk}{n} C_k^4 .
$$

则

$$
 \boxed{\displaystyle \sum_{n\ge2}\frac{A_n(m)}{(256m)^n}
 n(n-1)\left(n-\frac2{m-1}\right)
 =-\frac{2m^2}{(m-1)^2\pi^2}.} \tag{1}
$$

原稿的 $m=3$ 给出

$$
 \sum_{n\ge2}\frac{A_n(3)n(n-1)^2}{768^n}=-\frac9{2\pi^2}.
$$

**切比雪夫变换。** 设整数 $m\ge2$，$\lambda=\pi/(2m)$，$T_m(\cos x)=\cos(mx)$。取 $X_m(t)=(1-T_m(1-2t))/2$，则

$$
 \boxed{\displaystyle \sum_{n\ge2}D_n(X_m)
 \left(\frac{\sin^2\lambda}{1024}\right)^n
 n(n-1)\left(n-\frac{1+3\tan^2\lambda}{2}\right)
 =-\frac{m^3\tan^3\lambda}{\pi^2}.} \tag{2}
$$

**同一列系数的两个求值。** 设 $0<b<a<3b/2$，令

$$
 X(t)=1-(1-at)^2(1+bt)^2,\qquad B_n=D_n(X),\qquad d=a+b .
$$

则

$$
 \boxed{\begin{aligned}
 \sum_{n\ge2}\frac{B_n n(n-1)(dn-2a-8b)}{(1024a)^n}
 &=-\frac{8d^4}{a^3\pi^2},\\
 \sum_{n\ge2}\frac{B_n n(n-1)(dn-8a-2b)}{(-1024b)^n}
 &=-\frac{8d^4}{b^3\pi^2}.
 \end{aligned}} \tag{3}
$$

特别地，$(a,b)=(15,14)$ 给出 $X=1-(1-t-210t^2)^2$，以及

$$
 \begin{aligned}
 \sum_{n\ge2}\frac{B_n n(n-1)(29n-142)}{15360^n}
 &=-\frac{8\cdot29^4}{15^3\pi^2},\\
 \sum_{n\ge2}\frac{B_n n(n-1)(29n-148)}{(-14336)^n}
 &=-\frac{8\cdot29^4}{14^3\pi^2}.
 \end{aligned}
$$

## 为什么权重一定出现三次项

考虑

$$
 F_m(z)=\sum_{k\ge0}\frac{C_k^4}{256^k}\binom{mk}k
   \left(\frac{(m-1)^{m-1}}{m^m}\right)^k z^k,\qquad
 c_m=\sqrt{\frac{m}{2(m-1)}} .
$$

这里 $F_2(z)=\sum_{k\ge0}C_k^5(z/1024)^k$。从 $z<1$ 趋向 $1$ 时，

$$
 F_m(z)=U(z)+(1-z)^{3/2}V(z),\qquad V(1)=\frac{4c_m}{3\pi^2},
 \tag{4}
$$

其中 $U,V$ 在 $1$ 附近全纯。

为说明 (4)，把第 $k+1$ 项与第 $k$ 项的系数比写成

$$
 \frac{(k+1/2)^4\prod_{j=1}^{m-1}(k+j/m)}
      {(k+1)^4\prod_{j=1}^{m-1}(k+j/(m-1))}.
$$

记分子、分母的平移量分别为 $\alpha_j,\beta_j$，长度为 $r=m+3$，且 $\sum\beta_j-\sum\alpha_j=5/2$。令 $\theta=z\,d/dz$。递推给出方程

$$
 \left(\prod_j(\theta+\beta_j-1)-z\prod_j(\theta+\alpha_j)\right)F_m=0.
$$

最高阶导数系数为 $z^r(1-z)$。以 $w=1-z$ 代入 $w^\nu$，最低次项系数为
$(-1)^r\nu(\nu-1)\cdots(\nu-r+2)(\nu-3/2)$。因此在 $1$ 处有一支 $w^{3/2}$ 乘全纯函数。普通幂级数的前 $r-1$ 个系数可以任取，余下系数逐个确定，因递推从 $\nu=r-1$ 开始且此后指标多项式不为零。由正则奇点的幂级数法，这 $r$ 支收敛，故没有对数项。

由 Stirling 公式，$[z^k]F_m(z)\sim c_m k^{-5/2}/\pi^{5/2}$。于是
$\sqrt{1-z}\,F_m''(z)\to c_m/\pi^2$，这里用到
$\sqrt{1-z}\sum_{k\ge1} k^{-1/2}z^k\to\Gamma(1/2)$，令 $z=e^{-u}$ 即为 Riemann 和。对照 (4) 左边的二阶导数得到 $3V(1)/4=c_m/\pi^2$。

设 $H(t)=F_m(X(t))=\sum h_n t^n$，在 $t=\tau$ 有
$X(\tau)=1,\ X'(\tau)=0,\ X''(\tau)<0$。设沿 $t=\tau u$、$0\le u<1$ 的延拓取 (4) 中的实支，且幂级数收敛半径大于 $|\tau|$。写

$$
 \ell=|\tau|\sqrt{-X''(\tau)/2},\qquad
 \mu=2+\tau X'''(\tau)/X''(\tau).
$$

由于 $1-X(\tau u)=\ell^2(1-u)^2+O((1-u)^3)$，分歧项在 $u=1$ 的三次项是 $V(1)\ell^3(1-u)^3$。而

$$
 \sum_{n\ge2}h_n\tau^n n(n-1)(n-\mu)
 =\tau^3H'''(\tau)+(2-\mu)\tau^2H''(\tau).
$$

右边作用于 $U(X(t))$ 时只留下
$U'(1)\big(\tau^3X'''(\tau)+(2-\mu)\tau^2X''(\tau)\big)=0$。三次项贡献 $-6V(1)\ell^3$，所以

$$
 \boxed{\displaystyle
 \sum_{n\ge2}h_n\tau^n n(n-1)(n-\mu)
 =-\frac{8c_m\ell^3}{\pi^2}.} \tag{5}
$$

这里用 $|\tau|$ 是因为三次项按 $u$ 从左边趋近 $1$ 选支。这样 (3) 的两项符号相同。

## 代入三个多项式

对 (1)，用 $\binom nk\binom{mk}{n}=\binom{mk}k\binom{(m-1)k}{n-k}$ 得到

$$
 \sum_{n\ge0}A_n(m)(t/256)^n
 =F_m\left(\frac{m^m}{(m-1)^{m-1}}t(1-t)^{m-1}\right).
$$

在 $\tau=1/m$ 处，$\ell=c_m,\ \mu=2/(m-1)$。(5) 即得 (1)。

对 (2)、(3) 均有 $\sum D_n(X)(t/1024)^n=F_2(X(t))$，故取 $c_2=1$。
在 (2) 中写 $t=\sin^2 v$，则 $X_m(t)=\sin^2(mv)$。在 $v=\lambda$ 处

$$
 \tau=\sin^2\lambda,\qquad \ell=\frac{m\tau}{\sin(2\lambda)}
 =\frac m2\tan\lambda,\qquad
 \mu=2-\frac{3(1-2\tau)}{2(1-\tau)}.
$$

在 (3) 中写 $L(t)=(1-at)(1+bt)$，则 $X=1-L^2$。在两根上 $|L'|=d$ 且 $X'''/X''=3L''/L'$，于是

$$
 \begin{array}{c|cc}
 \tau&\ell&\mu\\ \hline
 1/a&d/a&2+6b/d\\
 -1/b&d/b&2+6a/d
 \end{array}
$$

把 (5) 乘以 $d$ 得 (3)。

## 收敛与实际比值

上述方程的有限奇点只可能是 $0,1$。原点所选解在 $0$ 全纯。凡 $1-X$ 在某点有二重零点，(4) 在该处便成为全纯展开。判断收敛半径还须留意绕过 $1$ 后再回到 $0$ 时所取的支。

先看 (1)。写 $u=mt$，则 $X=1$ 等价于

$$
 u=\left(\frac{m-1}{m-u}\right)^{m-1}.
$$

右侧在闭单位圆盘内导数的模不超过 $1$，除 $u=1$ 外严格小于 $1$。沿从 $u$ 到 $1$ 的线段积分可知，闭盘内唯一不动点是 $1$。它是二重根，且闭盘内 $X=0$ 只在原点成立。故 $F_m(X)$ 在此闭盘的一个邻域全纯，(1) 几何收敛。

对 $m=3$ 的 (1)，$1-X=(1-3t)^2(1-3t/4)$。经过 $1/3$ 后第一次再次遇到 $X=0$ 在 $\rho=1$，重数 $e=2$。对 (2)，$X_m=0,1$ 的全部根由 $t=\sin^2(j\pi/(2m))$、$0\le j\le m$ 给出，内点重数二、端点重数一。越过 $\tau$ 后第一个零点 $\rho=\sin^2(\pi/m)$ 的重数 $e$ 在 $m=2$ 时为一，在 $m>2$ 时为二。

对 (3)，$L=1$ 的根是 $0,-(a-b)/(ab)$，$L=-1$ 的根是

$$
 \rho=\frac{4}{a-b+\sqrt{(a-b)^2+8ab}},\qquad
 \rho'=\frac{4}{a-b-\sqrt{(a-b)^2+8ab}} .
$$

条件 $b<a<3b/2$ 给出 $1/a<1/b<\rho<|\rho'|$。从原点沿负实轴到 $-1/b$ 时，先经过 $-(a-b)/(ab)$，此时一直取 $F_2$ 在 $0$ 全纯的支。这一点因而是普通点。沿正实轴越过 $1/a$ 后在 $\rho$ 处回到 $X=0$，重数 $e=1$。

这三种情形都可沿实线到达圆盘内的各个候选奇点。沿途遇到的点逐个可去，绕各点的小圈均不改变所选支。这些小圈经上述路径接回基点生成穿孔圆盘的基本群，故幂级数至少在 $|t|<\rho$ 收敛。到达正实点 $\rho$ 前，所取的支已绕 $z=1$ 一周，(4) 里 $V$ 项变号。

下面证明这一回到零点的支在 $\rho$ 确实奇异，并给出系数的首项。只需处理 $F_2,F_3$，它们约去公共参数后均满足五阶方程

$$
 \theta^5F=z\prod_{j=1}^5(\theta+\alpha_j)F,\qquad
 \alpha=\left(\tfrac12,\tfrac12,\tfrac12,\tfrac12,\tfrac12\right)
 \quad\text{或}\quad
 \left(\tfrac12,\tfrac12,\tfrac12,\tfrac13,\tfrac23\right).
$$

在零点附近有至多四次的对数展开。这可将
$z^s\sum_{k\ge0}z^k\prod_j(\alpha_j+s)_k/(1+s)_k^5$
对 $s$ 求零至四阶导数看出，代入微分方程的余项是 $s^5z^s$。

令 $M_0,M_1$ 是绕两点的正向延拓算子，$N=M_0-I$。有 $N^5=0$，而 (4) 给出 $M_1=I+v\ell_0$，其中 $v=M_1F-F,\ \ell_0(F)=1$。在无穷远的指标为 $\alpha_j$，故

$$
 \Delta=\det(I-M_0M_1)=\prod_j(1-e^{-2\pi i\alpha_j})
 =\begin{cases}32 & (F_2),\\24 & (F_3).\end{cases}
$$

利用 $\operatorname{adj}(-N)=N^4$ 和秩一行列式公式得
$\Delta=-\ell_0(N^4v)$。若 $v$ 中最高次对数项为 $cF(z)\log^4z$，则
$N^4v=4!(2\pi i)^4cF$，所以 $c=-\Delta/(384\pi^4)\ne0$。

这证明 $\rho$ 是唯一最近的奇点。其局部首项为
$c e^4\log^4(1-t/\rho)$，其余是低次对数乘全纯函数，以及 $O((1-t/\rho)\log^4(1-t/\rho))$。因此

$$
 [t^n]F(X(t))\sim
 -\frac{\Delta e^4}{96\pi^4}\frac{\log^3 n}{n\rho^n}.
 \tag{6}
$$

具体地，对 $(1-t/\rho)^s$ 在 $s=0$ 求四次导数，由
$[t^n](1-t/\rho)^s=\rho^{-n}\Gamma(n-s)/(\Gamma(-s)\Gamma(n+1))$
得到 $\log^4(1-t/\rho)$ 的系数主项 $4\rho^{-n}\log^3 n/n$。乘以 $ce^4<0$ 即得 (6) 中的负号。其余对数次幂低一阶。把各全纯系数在 $\rho$ 取常数项后，余项在收敛圆上的切向导数至多有可积的对数奇性，分部积分即为 $O(\rho^{-n}/n)$。

所以 $m=3$ 的 (1)、任意 $m\ge2$ 的 (2) 及 (3) 两式的相邻通项比极限依次为

$$
 \boxed{\displaystyle
 \frac13,\qquad\frac{1}{2+2\cos(\pi/m)},\qquad
 \frac1{a\rho},\qquad-\frac1{b\rho}.}
$$

当 $(a,b)=(15,14)$ 时 $\rho=2/21$，后两比值恰为 $7/10,-3/4$。

[复核程序](verify_finite_pullbacks.py)核验多项式与生成函数、三次权重及四个原例的高精度和。
