# 十四条 $1/\pi^2$ 级数的球面映射度与留数证明

下表前八行是[原表](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2)的 13 条。最后一行 T24a 与下文五个有理点合计为[六条补充公式](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/more)。[四条有限和公式](https://ceruicis.github.io/reciprocal-of-pi-atlas/#pi2/finite)独立计数。三个分区均保留原有的归一化。

编号沿用[图谱](https://ceruicis.github.io/reciprocal-of-pi-atlas/)及其补充候选表。每条等式写成

$$
\sum_{n=0}^\infty
\frac{\prod_{\alpha\in A}(\alpha)_n}
     {(1)_n^5\prod_{\beta\in U}(1+\beta)_n}
q^nP(n)=\frac{C}{\pi^2}.
$$

各篇给出参数和权重系数。共轭的两式共用一张系数表。表中的 $d_*$ 为映射度或留数给出的带符号整数，$r$ 为求权重和有理差分项时有理数线性系统的秩。A、M 和 N 直接用插值和清分母核验。

|编号|阶数|$\deg P$|$d_*$|$r$|证明|差分证书|
|:---|---:|---:|:---|---:|:---|:---|
|A|7|4|$2$|—|[A](A_zh.md)|[JSON](A_certificate.json)|
|E+、E−|18|15|$2,-2$|132|[E](E_zh.md)|[JSON](E_certificate.json)|
|G+、G−|18|15|$-2,-2$|128|[G、J](GJ_zh.md)|[JSON](G_certificate.json)|
|J+、J−|18|15|$-6,2$|116|[G、J](GJ_zh.md)|[JSON](J_certificate.json)|
|K−|18|15|$-4$|142|[K−](K_minus_zh.md)|[JSON](K_minus_certificate.json)|
|M+、M−|25|22|$4,-28$|—|[M](M_zh.md)|[JSON](M_certificate.json)|
|N+、N−|25|22|$4,-12$|—|[N](N_zh.md)|[JSON](N_certificate.json)|
|O−|26|23|$-1$|—|[O](O_zh.md)|[JSON](O_certificate.json)|
|T24a，补充项|24|21|$2$|176|[T24a](T24a_zh.md)|[JSON](T24a_certificate.json)|

## 怎么读

可以先看 [A](A_zh.md)。在三重覆盖上，$d^2-6d+1=0$ 让配平方分成两支，取 $d=3-2\sqrt2$ 就解释了收敛比 $-(\sqrt2-1)^8/27$。配平方把问题变成计算一个到四维球面的映射度，拉回体积形式得到含行列式的积分。对同一个积分作常数项展开，得到超几何核乘有理函数 $T(n)$。最后用有理函数做一次差分，把 $T(n)$ 换成目标的多项式权重及相应的分母因子。映射度给出右边的常数。G 与 J 展示了同一个判别式分解如何导出不同的级数。

[M 的构造](M_construction_zh.md)把有理底面上的平方条件改写为亏格 2 曲线上的二次方程。表中 M 的两个整数由两次取留数得到。运行 [mproof.py](mproof.py) 可从 [M_aux.json](M_aux.json) 的四个多项式重建微分形式和差分证书。

[N 的构造](N_construction_zh.md)沿每条有理曲线固定一个坐标。由六个标记点得到 $\sigma^2-6\sigma+1=0$，两根分别给出 N+、N−。[六维球面积分公式](suspension_zh.md)让三个方程定义的曲面也可以直接使用映射度。

[O−](O_zh.md) 沿用 M 的曲线，把两次取留数换成一个沿曲线保持常数的双重级数。一个平方根奇点和环面上的两个交点分别给出一个 $1/\pi$。表中的 $-1$ 是除去 $\sqrt2 L$ 后的留数因子。

这是计算机辅助证明。解析部分、取向和边界条件写在正文，有限的代数计算附有可执行程序。搜索时的有限域点数和高精度符合度都不参与这些等式的证明。

## 如何复核

在本目录中，用启用断言的 Python 运行以下命令。快速检查只需标准库。

~~~sh
python verify_all.py --quick
~~~

[快速检查](read_certificates.py)从正文读取 $P$，从 JSON 读取 $T,R$。它验证分母在所有非负整数上非零，并在 $\mathbb Q(\sqrt2)$ 中清分母，按多项式次数上界验证差分等式及 $R(0)=0$。对共轭的两式，一次域运算同时覆盖两个嵌入。此步以给出的 $T$ 为起点。

~~~sh
python -m pip install -r requirements.txt
python verify_all.py --sphere
~~~

这一层从曲面或双重级数重算微分形式、常数项和九份差分证书，并在临时目录中重新求解 O− 的微分恒等式。[a6proof.py](a6proof.py) 与 [n6proof.py](n6proof.py) 分别完成 A 和 N 的代数计算。[from_surface.py](from_surface.py) 给出 K− 和 T24a 由曲面求出权重的过程，E、G、J 的相应运算在 [eproof.py](eproof.py) 和 [gjproof.py](gjproof.py) 中。[check_k_curve.py](check_k_curve.py) 另验 K− 的曲线恒等式。

## 同期的独立结果

- [二十五阶有理点及其 WZ 族](mn_wz_zh.md) 从配平方导出证书。在 M、N 的同一个核上，得到 $q=-2^{32}/(3^{15}5^5)$、右端 $62342309294899200/\pi^2$ 的公式。该有理点单独列出。
- [第二个二十五阶有理点及其 WZ 族](mn2_wz_zh.md) 在同一核上给出 $q=-2^{24}/(3^{15}5^5)$、右端 $189995609279692800/\pi^2$ 的公式。正文同时证明用来计算边界的 Guillera 级数。
- [两个二十五阶公式的连续参数版](mn_shift_zh.md) 用终止值和 Fourier 系数确定边界，给出第二组各偶阶调和数的伴随式，以及第一组三次项中的 $\zeta(3)$。
- [一次 WZ 对及任意允许的有理斜率](linear_pair_zh.md) 同时给出收敛比 $1/64,-5^5/2^{19},16/729$ 三式及其推广。
- [连续参数恒等式](linear_shift_zh.md) 说明如何沿两条边平移，并给出两边之差。脚本中的数值比较用于检查例子。
- [T0 的单独证明](T0_WZ_zh.md) 给出上述 $16/729$ 一式的另一组证书。它只计作一条公式。
- [四条有限和公式](finite_pullbacks_zh.md) 证明原搜索稿附录的四个等式，并给出收敛分析。式 (6) 中次要分支的系数渐近须带负号。四式不计入上表。
- [A、M、N 的一次截面限制](elliptic_low_zh.md) 证明两种椭圆曲线模型的截面次数下界。M 的证明采用亏格 2 曲线上的共轭点对。

- [同底数的参数交换和二重积分](twins_zh.md) 把 B±、C、C14、D20 的完整左端化为同一个三阶函数的二重积分，最高只需二次微分。B± 的特殊值仍待证明。

以下命令连同以上补充材料一起核验。脚本只读本目录中的输入，无须访问图谱、下载搜索缓存或运行发现程序。

~~~sh
python verify_all.py
~~~

若本地另有图谱仓库，运行 [check_atlas.py](check_atlas.py) 可以逐项核对原表 13 条及补充 6 条的上下参数、收敛比、权重和右端。

~~~sh
python check_atlas.py /path/to/reciprocal-of-pi-atlas
~~~
