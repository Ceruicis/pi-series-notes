# 从三个方程到六维球面的积分

设要在五个变量中计算超曲面 $R=0$ 上的一个周期。若给出一张曲面，沿它 $D$ 成为平方，并且这张曲面在五维空间中是三个方程的公共零点，就可以多引进一个变量 $\tau$。这样只需在五维空间分解 $D+\tau R$，不必在 $R=0$ 内部另外找两个全局方程。[N± 的证明](N_zh.md)用到了这个办法。

## 积分公式

令 $\Gamma$ 为 $R=0$ 光滑部分中紧致、定向、无边界的实四维流形，允许用有限覆盖。假定在 $\Gamma$ 附近可取乘积形的复法向坐标 $\eta$，使

$$
 R=K\eta,\qquad K\ne0.
$$

假定 $D|_\Gamma$ 有一个光滑的非零平方根 $y_0$。以下函数在所用邻域内全纯。给定

$$
 D+\tau R=Q^2+\sum_{\nu=1}^3 F_\nu(M_\nu+\tau B_\nu),
 \quad
 f=(F_1,M_1+\tau B_1,F_2,M_2+\tau B_2,F_3,M_3+\tau B_3,Q)^{\mathsf T},
$$

其中 $Q,F_\nu,M_\nu,B_\nu$ 都与 $\tau$ 无关。定义五形式 $\omega_k$ 使得

$$
 \det(f,df,\ldots,df)=
 \left(\omega_0+\tau\omega_1+\tau^2\omega_2\right)\wedge d\tau .
$$

这里左边在六个向量 $e_i$ 上的值按 $\det(f,df(e_1),\ldots,df(e_6))$ 定义，无阶乘因子。$\partial_\tau f$ 已占去三个含 $\tau$ 的位置之一，故次数至多二。

留数取把 $d\eta$ 写在最右边时 $d\eta/\eta$ 的系数，$D^{1/2}$ 沿法线从 $y_0$ 延拓。存在整数 $d_*$ 使

$$
 \boxed{\displaystyle
 \frac1{(2\pi\mathrm i)^4}\int_\Gamma
 \sum_{k=0}^2 c_k\,\operatorname{Res}_{\eta=0}
 \frac{D^{k-5/2}\omega_k}{R^{k+1}}
 =\frac{4d_*}{15\pi^2},\qquad
 (c_0,c_1,c_2)=\left(-\frac45,-\frac8{15},-\frac{32}{15}\right).}        \tag{S}
$$

## 证明

在每个基点上接一个二球。令 $-1\le w\le1$，$\theta$ 是经度，取

$$
 \eta=\epsilon\sqrt{1-w^2}\,e^{\mathrm i\theta},\qquad
 y=y_0\big(w+\mathrm i(1-w^2)\big),\qquad
 \tau=\frac{y^2-D}{R}.
$$

取向按基底、$\theta,w$ 的次序。由紧致性可统一取充分小的 $\epsilon>0$。两极处 $\tau$ 仍光滑，因为 $D-D|_{\eta=0}$ 被 $\eta$ 整除，且 $(1-w^2)/\eta=\bar\eta/\epsilon^2$。整个球上 $y\ne0$，且 $D+\tau R=y^2$。

用 $C$ 将 $f$ 的前三对坐标逐对从 $(a,b)$ 变为 $((a+b)/2,(a-b)/(2\mathrm i))$，保持最后一项。则 $Z=Cf/y$ 落在复二次曲面 $\sum Z_i^2=1$ 上。其全纯顶次形式 $\Omega_Z(e_1,\ldots,e_6)=\det(Z,e_1,\ldots,e_6)$ 是闭的。写 $Z=\xi+\mathrm i\zeta$，由 $\xi\cdot\zeta=0,\ |\xi|^2=1+|\zeta|^2$，可沿

$$
 \sqrt{1+s^2|\zeta|^2}\,\frac{\xi}{|\xi|}+\mathrm i s\zeta,\qquad 1\ge s\ge0
$$

变形到实球面。故 $\Omega$ 的拉回积分等于 $\operatorname{vol}(S^6)d_*=16\pi^3d_*/15$，其中 $d_*$ 为实映射的总映射度。

另一方面，归一化因子求导产生的项均与行列式首列平行。由于 $\det C=-\mathrm i/8$，拉回形式为

$$
 -\frac{\mathrm i}{8}
 \sum_{k=0}^2
 \frac{2y^{-6}(y^2-D)^k}{R^{k+1}}\,\omega_k\wedge dy .
$$

这里用了 $d\tau=2y\,dy/R$ 模去五维空间中的微分。先固定 $w$ 对 $\theta$ 积分便得到 $2\pi\mathrm i$ 倍的法向留数。再沿 $y$ 从 $-y_0$ 到 $y_0$ 积分。取留数前可把这两个端点改成 $-\sqrt{D(\eta)},\sqrt{D(\eta)}$。端点各移动 $O(\eta)$，被积函数的分子在这段上有因子 $(y^2-D)^k=O(\eta^k)$，积分之差为 $O(\eta^{k+1})$，对留数无贡献。路径始终避开零，且下式的被积函数有单值原函数。于是

$$
 \int_{-\sqrt D}^{\sqrt D}2y^{-6}(y^2-D)^k\,dy
 =4D^{k-5/2}\sum_{j=0}^k\binom{k}{j}\frac{(-1)^{k-j}}{2j-5}
 =c_kD^{k-5/2}.
$$

比较两次积分，用 $(-\mathrm i/8)(2\pi\mathrm i)^5=4\pi^5$，便得 (S)。
