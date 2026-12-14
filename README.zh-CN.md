# 奇完全数论文的 Lean 4 验证

[English](README.md) · [定理入口](OddPerfect.lean) · [公理报告](verification.txt)

本文档对应 *Divisor-sum overlap and size bounds for odd perfect numbers* 中的编号。工程主要覆盖第 5、6 节。所用 Lean 版本为 4.28.0，只依赖该版本自带的 Std。

**定理 6.1 的主界已完成。** 从正奇数的约数和等于自身两倍，可以推出

$$
\operatorname{rad}(N)^{22} \le 2^{220}N^{13}.
$$

取正的 22 次方根，即得到原文的 $\operatorname{rad}(N)\le 2^{10}N^{13/22}$。主界没有假设任何外部数论定理。它是对所有假想奇完全数的必要条件，不能由此推出奇完全数存在、只有有限多个或不存在。

## 先核对命题

入口文件为 `OddPerfect.lean`。打开 `verification.txt` 可以看到编译记录、定理签名、定义、公理依赖和各输入文件的 SHA-256。以下为 Lean 接口，省略证明体。

```lean
theorem theorem61 {n : Nat} (hn : OddPerfect n) :
    rad n^22 ≤ 2^220*n^13

theorem theorem61_593 {n : Nat} (hn : OddPerfect n)
    (big : 10^1500 < n) : rad n^1000 < n^593
```

在 `OddPerfect/Divisors.lean` 中，`OddPerfect n` 定义为 `0 < n ∧ n%2=1 ∧ sigma n = 2*n`。`sigma` 从 0 到 $n$ 筛出所有整除 $n$ 的自然数后求和。由于 $n>0$，0 不会入选。`rad` 从同一列表筛出素数后求积。`Prime p` 要求 $p>1$，且每个自然数因子等于 1 或 $p$。`Exact p a n` 表示 $p^a\mid n$ 且 $p^{a+1}\nmid n$。

`OddPerfect.rows` 从上述定义构造互异奇素数幂分解。`sigma_as_product`、`primeList_perm` 和 `rad_as_product` 将约数和、素因子列表及其乘积与论文的行表达式对应起来。`perfect_iff` 给出这两种完全性条件的等价性。

## 逐项验证范围

| 论文位置 | Lean 中的入口 | 结果和限制 |
|---|---|---|
| 第 1 节 | `euler`、`cut` | 欧拉分解中唯一奇指数的同余限制，以及式 (1.2) 的整数关系与严格不等式。没有覆盖完整的命题 1.1。 |
| 计算 3.1 | `extras/certificate.js` | 在 Node.js 中独立运行论文附录程序。详见下文。 |
| 定理 5.1 | `theorem51_general` | 对任意正整数 $a$，令 $m=a(a+1)+1$，验证 $(p^a)^{2m+1}<(16N)^m$。 |
| 定理 5.1 | `theorem51_linear`、`theorem51_square`、`theorem51_non_linear` | $a=1$ 时 $p^3\le16N$，$a=2$ 时 $p^5<64N$，并验证后一界对所有 $a\ge2$ 成立。 |
| 定理 6.1 | `theorem61` | 第一界完整证明。引理 6.2 至 6.4 及三类供应情形全部纳入同一证明。 |
| 定理 6.1 的推论 | `theorem61_593` | 在 $10^{1500}<N$ 这一显式输入下证明 $\operatorname{rad}(N)^{1000}<N^{593}$。 |
| 推论 7.1 | `three_fifths`、`corollary71` | 第一比较用到上述下界。完整比较再给定 $N<2^{4^k}$，其中 $k$ 是互异素因子个数。 |
| 定理 8.1 | `theorem81_general`、`B8_zero` | 验证 $N=q^e M^2$ 中普通部分的平方表示、$U\mid M$、$q^{e-B}U^4\le2M^4$，以及 $q\equiv2\bmod 3$ 时 $B=0$。未覆盖 $e=5,9$ 的两条加强界。 |
| 定理 9.1 | `g3_bound`、`theorem91_g3` | 验证 $3^{g_3}\mid N$ 和 $g_3\le v_3(N)$。未覆盖渐近下界。 |

未完成的内容还包括第 2 节、第 4 节的固定支撑有限性、第 10 至 18 节的命题、引理及定理。特别是第 4 节用到的单位方程、有理整数点有限性等外部结果未在本工程中证明。第 19 节列出了论文仍然开放的问题。

## 如何复核

安装与 `lean-toolchain` 一致的 Lean 4.28.0，在解压后的工程根目录运行

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

也可以用 Python 3.9 以上版本运行以下命令。默认会新建临时目录，只拷贝构建输入，从头编译，并更新 `Audit.lean` 和 `verification.txt`。无需安装 Python 第三方包。

```sh
python verify.py
```

`python verify.py --incremental` 可以复用本地 Lake 的缓存。源码包不包含编译缓存、Lean 可执行文件、外部论文 PDF 或帐号信息。

`Audit.lean` 对工程中所有公开的 `theorem` 逐条运行 `#print axioms`。验证程序检查报告是否漏项，并仅接受 `propext`、`Classical.choice`、`Quot.sound`。所有私有引理在构建时也经过 Lean 检查。源码没有证明占位符、自设公理或 `native_decide`。引理 6.4 的小范围分支通过 `decide +kernel` 完成。

定理参数属于逻辑前提，不会出现在 `#print axioms` 的公理清单中。例如 `theorem61_593` 明确带有参数 `big`，所以检查时要同时阅读签名和公理报告。Lean 检查的是已经写下来的形式命题，论文文字与形式命题之间的对应仍需要读者核对。

## 证明路线与可核对的差异

### 第 5 节

一般指数界的证明见 `Lifting.lean`、`GeneralLocal.lean` 和 `General.lean`。代码先控制每行的最大公因数，再相乘。它避免了把原文逐个素因子的估计当作前提。

平方情形用 `Order.lean` 中的初等论证替代原文在局部估计中使用的完全幂分类。考虑由素数 $p$ 整除的行 $\sigma(x^c)=pd$。令 $z=(x-1)d=w+1$，则 $zp+1=x^{c+1}$。在需要排除的情形中 $1<w$ 且 $2\le j\le c$。如果 $F(w)=x^j$，就有

$$
x^j=zw+1\le z^2,\qquad x^j\equiv x^{c+1}\equiv1\pmod z.
$$

将 $c+1$ 对 $j$ 取余得到 $r$。若 $0<r<j$，则 $x^r$ 和 $x^{j-r}$ 都大于 1 且模 $z$ 余 1，两者都大于 $z$，乘积却不超过 $z^2$。故 $j\mid c+1$，于是 $zw=x^j-1$ 整除 $zp=x^{c+1}-1$。这给出 $w\mid p$，与 $1<w<p$ 矛盾。这里用到了 $p$ 的素性。单行提供 $p^2$ 的分支另由 `single_supplier` 直接证明。

### 第 6 节

工程中的 `W t` 是论文中 $W(T)$ 的平方，单行权重为 $x^{13a_x-22}$。`Target p A (W t)` 是式 (6.7) 的整数版本 $p^{14}\le 2^{200}A^9 W(T)^2$。

| 证明阶段 | 查阅文件与定理 |
|---|---|
| 权重恒等式、较小的特殊素数及高次幂分支 | `Radical.lean` 中的 `weight_identity`、`high_supplier` 和 `no_square_supplier` |
| 引理 6.2 | `Enlarge.lean`、`Gap.lean`、`Supply.lean`、`Costs.lean`、`Growth.lean`。`growth0` 至 `growth3` 的指数分别是 8、12、14、15，对应原文指数的四倍。 |
| 引理 6.3 | `Minima.lean` 中的 `lemma63_two` 和 `lemma63_minima`，对应式 (6.3) 和式 (6.4) |
| 引理 6.4 | `Return.lean` 中的 `no_double_return` 和 `short_return_estimates` |
| 情形 I、II | `CaseI.lean`、`Mixed.lean`、`CaseII.lean`，分别处理单条平方行及一条平方行与一条更高次幂行 |
| 情形 III | `ReturnPair.lean`、`PairSupply.lean`、`PairEasy.lean`、`CaseIII.lean` 和 `Pair.lean`，处理两条不同的平方行 |
| 合并 | `Reduction.lean` 中的 `square_radical` 和 `radical_reduction`，最终由 `OddPerfect.lean` 的 `theorem61` 调用 |

在式 (6.11) 附近，代码先用 $v\mid (B+t+t^2)p+(1+A)t^2-1$ 构造正整数商，再分别处理 $v=tp+u$ 和 $tp=v+u+1$。这使两条同余推导都可以留在自然数中。最后一处分支放宽了局部常数，仍能在统一的整数次幂下比较 824、785 与目标 784。最紧的比较对应原文的 $1/112$ 指数差。最终主界的常数没有改变。

### 数值推论与外部输入

论文引用的 [Ochem–Rao 下界](https://doi.org/10.1090/S0025-5718-2012-02563-4) 和 [Nielsen 上界](https://mathdept.byu.edu/~pace/upper_bound_web.pdf) 分别作为显式参数 `big` 和 `upper`。这两项文献结果本身没有在此重证。`corollary71` 用整数次幂写出对数比较，例如 $N^{P^{80}}<2^{N^{48}}$ 等价于 $P^{80}\log_2 N<N^{48}$。工程没有引入实数对数库。

### 附录程序的独立复现

在工程根目录执行

```sh
node extras/certificate.js
```

本次使用 Node.js v24.21.0，得到 `{"limit":4000000,"tested":2000000,"survivors":[]}`。这表示所有 $1\le Q<4\,000\,000$ 的奇数均未通过程序的必要条件筛选。被枚举的量是重叠商 $Q$。程序本身及每条筛选规则对所有奇完全数的适用性没有在 Lean 中证明。保留的程序和原始输出在 `extras` 目录。

## 版本核对

论文中的链接指向本次核验使用的 Git 提交。复核时请先选择对应版本，再将 `verification.txt` 末尾的 SHA-256 与本地重新生成的清单逐项比较。运行时间和构建顺序可能因机器不同而变化。
