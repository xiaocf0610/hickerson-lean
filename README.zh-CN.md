# Hickerson 猜想与连续合数乘积

[英文论文](paper/hickerson.pdf) · [Lean 定理](proof/formal/upstream/Hickerson/Audit.lean#L43) · [逐节索引](proof/paper-index.md) · [复现指南](proof/README-zh.md) · [English](README.md)

把 $n!$ 写成若干个更小的阶乘的乘积，要求每个阶乘的下标都在 $2$ 到 $n-2$ 之间。**遍历所有 $n$，总共只有四组解。**

这就是 Hickerson 猜想。我们证明了这个猜想，并把问题推广到连续合数乘积的任意正整数次幂。完整证明已用 Lean 4 形式化。

## 哪些阶乘能分解成更小的阶乘？

同一个阶乘可以重复使用，交换因子顺序算同一种分解。四组解中，有两组来自 $10!$。

$$
10! = 7!\cdot 6! = 7!\cdot 5!\cdot 3!.
$$

为什么排除 $(n-1)!$？因为任取整数 $r\ge 3$，令 $n=r!$，就有 $n!=(n-1)!\cdot r!$。这样已经能得到无穷多组解。

Erdős 问，加上这个限制后，所有 $n$ 的解合起来是否只有有限多组？[Hickerson 猜想](https://old.renyi.hu/~p_erdos/1976-39.pdf#page=4)，除了 $10!$ 的两组解，就只剩下这两组。

$$
9! = 7!\cdot (3!)^2\cdot 2!, \qquad 16! = 14!\cdot 5!\cdot 2!.
$$

这四组等式早已为人所知。[Prizmic 用 Lean 证明了 Erdős 第 373 题](https://github.com/markprizmic1-source/erdos373-lean/tree/95789428061ba23a3fcda5509c0dbede0acbbc17)，即解集有限。仅凭有限性，仍然无法排除在某个极大的 $n$ 处出现第五组解。

当右边恰有两个阶乘时，[Surányi 猜想的证明](https://github.com/Siddhartha-Mahajan/suranyi-lean/tree/4bed305bd6c6483ccb9302893305b21e50e759c0)表明只有 $10!=7!\cdot 6!$ 这一组。允许任意多个阶乘时，[Nair 和 Shorey](https://hrj.episciences.org/5117/pdf#page=4) 在 $n\le\exp(80)$ 的范围内确认了这份清单，并在 Baker 的显式 $abc$ 猜想下证明了完整结论。**本文无需这一假设就排除了所有其他解。**

## 为什么四组解来自三个区间？

把 $10!$ 的两种分解都约去 $7!$，就得到

$$
8\cdot9\cdot10 = 720 = 6! = 5!\cdot 3!.
$$

这两组解对应同一个区间 $[8,10]$。同样地，约去 $9!$ 和 $16!$ 的分解中最大的阶乘，分别留下 $8\cdot9$ 和 $15\cdot16$。

设右边最大的阶乘是 $b!$。约去它以后，左边剩下 $(b+1)(b+2)\cdots n$，至少有两项。假如其中有个素数 $p$，它就大于 $b$，不可能整除右边剩下的任何一个阶乘。所以从 $b+1$ 到 $n$ 的每个整数都是合数。

## 取幂会带来哪些变化？

记 $W$ 为一段连续整数的乘积，要求至少有两项，且每一项都是合数。对正整数 $e$，我们考虑把 $W^e$ 写成下标至少为 $2$ 的阶乘的乘积。

取幂确实会产生新的分解。例如 $72=8\cdot9$ 只有 $2!\cdot (3!)^2$ 这一种分解。到了 $72^2$，除了把原来的分解平方，还有 $4!\cdot (3!)^3$ 这一种。

那么，如果 $W$ 本身不能分解，有没有某个正整数次幂可以？

**取幂不会增加新的区间。** 论文定理 1.1 表明，只要有一个正整数 $e$ 使 $W^e$ 能分解，区间就必定是下表中的三个之一。对这三个区间，每个正整数次幂都能分解，表中列出了所有可能。

| 区间 | $W$ | $W^e$ 的全部分解 | 整数参数 |
| --- | ---: | --- | --- |
| $[8,9]$ | 72 | $(2!)^{e-2j}(3!)^{2e-j}(4!)^j$ | $0\le j\le\lfloor e/2\rfloor$ |
| $[8,10]$ | 720 | $(3!)^{e-j}(5!)^{e-j}(6!)^j$ | $0\le j\le e$ |
| $[15,16]$ | 240 | $(2!)^e(5!)^e$ | 唯一 |

取 $e=1$，三行分别给出一种、两种和一种分解。前两行乘回 $7!$，第三行乘回 $14!$，就得到开头的四组等式。这就是论文的推论 1.2。

## 怎样一次处理所有幂次？

记 $P$ 为 $W$ 的最大素因子，用 $v_P(W)$ 表示它在 $W$ 中的指数。只要 $W^e$ 有一种阶乘分解，就能推出下面这个与 $e$ 无关的整除条件。

$$
(P!)^{v_P(W)}\mid W.
$$

在分解中，每个含有素因子 $P$ 的阶乘，下标都至少是 $P$，又一定小于 $2P$。伯特兰定理保证 $P$ 和 $2P$ 之间有一个素数。如果下标达到 $2P$，这个素数也会整除 $W$，与 $P$ 是最大素因子矛盾。

因此，每个这样的阶乘都是 $P!$ 的倍数，且恰好贡献一个因子 $P$。这样的阶乘共有 $e\cdot v_P(W)$ 个，于是 $(P!)^{e\cdot v_P(W)}\mid W^e$。比较两边各素因子的指数，就能消去 $e$。

例如 $14\cdot15=210$ 的最大素因子是 $7$。因为 $7!$ 不整除 $210$，所以 $210$ 的任何正整数次幂都不能写成阶乘的乘积。

接下来要给区间右端点 $n$ 找到上界。论文第 2–4 节把上述整除条件与[循环高度定理](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal)结合，得到 $n\le 10^{10000}$。这个范围仍然大到无法逐个检查。第 5 节利用 $2$ 和 $3$ 在 $W$ 中的指数，通过同余条件成批排除区间。第 6 节处理小范围，并确定表中的全部分解。

## 阅读与复核

- **读论文**　[第 1 节](paper/hickerson.pdf)还给出了用素因子指数向量表述的等价条件。推论 1.3 讨论 $(n!)^e$ 的分解中最大下标不超过 $n-2$ 且至少出现 $e$ 次的情形。[TeX 源码](paper/hickerson.tex)随文提供。
- **看 Lean 命题**　从 [`Paper.four`](proof/formal/upstream/Hickerson/Audit.lean#L43) 的四组解读起，再看 [`Paper.intervals`](proof/formal/upstream/Hickerson/Audit.lean#L17) 和 [`Final.power_iff`](proof/formal/upstream/Hickerson/Final.lean#L60)。[逐节索引](proof/paper-index.md)与[证明结构](proof/proof-map.md)可用于追踪中间结果。
- **复核证明**　[中文指南](proof/README-zh.md#复核)分别说明如何构建完整的 Lean 证明和用 Python 独立复核数值。在仓库根目录用 Python 3.10 或更高版本运行 `python -B -X utf8 scripts/check.py --full`，可以核对论文与证明包的文件校验值，并重算数值结果。

**预印稿** · Chufeng Xiao, [*Hickerson’s conjecture and products of consecutive composite integers*](paper/hickerson.pdf).

在数学推导、证明的 Lean 形式化以及论文的撰写与审读中，我们通过 OpenAI Codex 广泛使用了 GPT-6.3 Astra。

引用 [Lean 形式化成果](CITATION.cff)时，请注明所用的提交版本。另见[原创代码许可](LICENSE)和[各类材料的许可范围](LICENSING.md)。
