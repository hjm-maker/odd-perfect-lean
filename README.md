# Odd perfect numbers in Lean 4

[中文说明](README.zh-CN.md) · [Theorem statements](OddPerfect.lean) · [Build and axiom report](verification.txt)

This repository accompanies *Divisor-sum overlap and size bounds for odd perfect numbers*. It gives formal proofs of the prime-power bounds in Theorem 5.1 and the main radical bound in Theorem 6.1. If $N$ is a positive odd integer with $\sigma(N)=2N$, the latter says

$$
\operatorname{rad}(N)^{22} \leq 2^{220}N^{13}.
$$

Taking positive 22nd roots gives $\operatorname{rad}(N)\leq 2^{10}N^{13/22}$. The proof starts with the sum of the divisors of $N$ and the product of its distinct prime divisors. It requires no external size bound or numerical search.

## Reproduce the proofs

Use Lean 4.28.0, including Lake and the bundled standard library. [Elan](https://github.com/leanprover/elan) reads the pinned [toolchain](lean-toolchain). There are no external Lean packages. From the repository root, run

```sh
lake build
lake env lean -DwarningAsError=true Audit.lean
```

For a clean build and an automated check of the axiom list, run the following with Python 3.9 or later. No Python packages are required.

```sh
python verify.py
```

[The script](verify.py) copies the sources and Lake configuration into a fresh directory, builds 31 modules, and regenerates [Audit.lean](Audit.lean) and [verification.txt](verification.txt). The reference run checked 163 exported theorems. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. Compare the input hashes at the end of the report to identify the sources. Build times and parallel build order may vary.

## Match the statements to the paper

All declarations below are in the `OPN` namespace. [Divisors.lean](OddPerfect/Divisors.lean) defines `OddPerfect`, `sigma` and `rad`, and proves the passage to prime-power factorizations. In [Basic.lean](OddPerfect/Basic.lean), `Prime p` requires $p>1$ and every divisor to be $1$ or $p$. The condition `Exact p a n` means $p^a\parallel n$.

| Paper | Lean declaration | Scope |
| --- | --- | --- |
| Theorem 5.1 | `theorem51_general` | For $m=a(a+1)+1$, proves $(p^a)^{2m+1} < (16N)^m$ when $a>0$. |
| Theorem 5.1 | `theorem51_linear`, `theorem51_square`, `theorem51_non_linear` | Proves $p^3\leq16N$ for $a=1$ and $p^5<64N$ for $a=2$ and, more generally, $a\geq2$. |
| Theorem 6.1 | `theorem61` | Proves the displayed radical bound from `OddPerfect n` alone. |
| Theorem 6.1, numerical consequence | `theorem61_593` | Given $N>10^{1500}$, proves $\operatorname{rad}(N)^{1000}<N^{593}$. |
| Corollary 7.1 | `corollary71` | Uses both $N>10^{1500}$ and $N<2^{4^k}$, where $k$ counts distinct prime factors. |
| Theorems 8.1 and 9.1 | `theorem81_general`, `theorem91_g3` | Covers the general two-way divisibility bound and $g_3\leq v_3(N)$. The special improvements for $e=5,9$ and the asymptotic estimates are outside the formalization. |

Axiom reports do not list theorem hypotheses. The [Ochem–Rao lower bound](https://doi.org/10.1090/S0025-5718-2012-02563-4) and [Nielsen upper bound](https://mathdept.byu.edu/~pace/upper_bound_web.pdf) appear as explicit arguments `big` and `upper` where needed. Their proofs are external.

The formal proofs sometimes use different arguments. For example, [Order.lean](OddPerfect/Order.lean) uses a multiplicative-order argument in the square case of Theorem 5.1. [Reduction.lean](OddPerfect/Reduction.lean) combines the three supplier cases for Theorem 6.1. The fixed-support finiteness theorem in Section 4 and the later height arguments are outside the scope of these checks. The results leave the existence and overall finiteness of odd perfect numbers open.

## Reproduce Computation 3.1 separately

Appendix A gives the [JavaScript search](extras/certificate.js). Run it with Node.js (tested with v24.21.0).

```sh
node extras/certificate.js
```

[Reference output](extras/certificate-result.json)

```json
{"limit":4000000,"tested":2000000,"survivors":[]}
```

The program tests the two million odd overlap quotients $1\leq Q<4{,}000{,}000$. None passed its necessary conditions. Section 3 gives the mathematical justification for the tests. The program and the correctness of its pruning rules have not been verified in Lean.
