# Hickerson 阶乘乘积猜想的证明与推广

**Chufeng Xiao** · [论文与 Lean 证明于 2026 年 12 月 20 日首次公开](https://github.com/xiaocf0610/hickerson-lean/releases/tag/v1.0.0) · [English](README.md)

[修订稿 PDF](paper/revised/hickerson.pdf) · [首发稿 PDF](paper/hickerson.pdf) · [Palomar 核验记录](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1) · [Lean 证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean) · [Zenodo 归档](https://doi.org/10.5281/zenodo.25453933) · [如何引用](#如何引用)

**我们无条件证明了 Hickerson 猜想。** 对方程 $n!=a_1!\cdots a_k!$，要求 $k\ge 1$ 且 $2\le a_i\le n-2$。不计因子顺序，所有 $n$ 合起来恰有四组解，其中 $n=9$ 有一组，$n=10$ 有两组，$n=16$ 有一组。这四个等式早已为人所知。本文证明，即使不预先限制因子个数，也不可能出现第五组解。

**更一般地，我们给出了适用于所有正整数次幂的完整分类。** 取至少两个连续整数，要求每一项都是合数，记它们的乘积为 $W$。存在正整数 $e$ 使 $W^e$ 能写成阶乘 $u!$（$u\ge2$）的乘积，当且仅当所取区间是 $[8,9]$、$[8,10]$ 或 $[15,16]$。我们给出了每个正整数幂次下的全部分解，并在最大下标至少出现 $e$ 次的条件下，[精确算出 $(n!)^e$ 的分解数](#阶乘的幂有多少种分解)。

完整证明已用 Lean 4 形式化。[Palomar 核验通过的九条命题](proof/README-zh.md#palomar-核验)涵盖上述分类及其推论。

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

[Prizmic 用 Lean 证明了 Erdős 第 373 题](https://github.com/markprizmic1-source/erdos373-lean/tree/95789428061ba23a3fcda5509c0dbede0acbbc17)，即解集有限。仅凭有限性，仍然无法排除在某个极大的 $n$ 处出现第五组解。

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

**取幂不会增加新的区间。** [定理 1.1 和表 1](paper/revised/hickerson.tex#L122-L147) 表明，只要有一个正整数 $e$ 使 $W^e$ 能分解，区间就必定是下表中的三个之一。对这三个区间，每个正整数次幂都能分解。

| 区间 | $W$ | $W^e$ 的全部分解 | 整数参数 | 分解数 |
| --- | ---: | --- | --- | ---: |
| $[8,9]$ | 72 | $(2!)^{e-2j}(3!)^{2e-j}(4!)^j$ | $0\le j\le\lfloor e/2\rfloor$ | $\lfloor e/2\rfloor+1$ |
| $[8,10]$ | 720 | $(3!)^{e-j}(5!)^{e-j}(6!)^j$ | $0\le j\le e$ | $e+1$ |
| $[15,16]$ | 240 | $(2!)^e(5!)^e$ | 唯一 | $1$ |

取 $e=1$，三行分别给出一种、两种和一种分解。前两行乘回 $7!$，第三行乘回 $14!$，就得到[推论 1.2](paper/revised/hickerson.tex#L160-L169) 中的四组等式。

即使把问题放宽到实系数，答案仍是这三个区间。具体而言，恰好在这三种情形下，$W$ 的素因子指数向量能写成有限多个阶乘 $u!$ 的素因子指数向量的非负实线性组合，其中 $u\ge2$。

## 阶乘的幂有多少种分解

固定正整数 $e$，把 $(n!)^e$ 写成下标在 $[2,n-2]$ 内的阶乘的乘积。假设**最大下标 $b$ 至少出现 $e$ 次**。约去 $(b!)^e$ 后，左边恰好是区间 $[b+1,n]$ 的乘积的 $e$ 次幂。对照上表，每一行剩下的阶乘下标都严格小于 $b$。

因此 $b$ 恰好出现 $e$ 次，且 $(n,b)$ 恰有 $(9,7)$、$(10,7)$ 和 $(16,14)$ 三种可能。把各行的分解数相加，就得到[推论 1.3](paper/revised/hickerson.tex#L174-L191)。不计因子顺序，所有 $n$ 合计的分解数为

$$
(\lfloor e/2\rfloor+1)+(e+1)+1=\lfloor e/2\rfloor+e+3.
$$

例如 $e=2$ 时共有六种这样的分解。其中的 $(9!)^2=(7!)^2\cdot 4!\cdot (3!)^3$ 无法由原来四组等式中的任何一组直接平方得到。

## 怎样一次处理所有幂次？

记 $P$ 为 $W$ 的最大素因子，用 $v_P(W)$ 表示它在 $W$ 中的指数。只要 $W^e$ 有一种阶乘分解，就能推出下面这个与 $e$ 无关的整除条件。

$$
(P!)^{v_P(W)}\mid W.
$$

在分解中，每个含有素因子 $P$ 的阶乘，下标都至少是 $P$，又一定小于 $2P$。伯特兰定理保证 $P$ 和 $2P$ 之间有一个素数。如果下标达到 $2P$，这个素数也会整除 $W$，与 $P$ 是最大素因子矛盾。

因此，每个这样的阶乘都是 $P!$ 的倍数，且恰好贡献一个因子 $P$。这样的阶乘共有 $e\cdot v_P(W)$ 个，于是 $(P!)^{e\cdot v_P(W)}\mid W^e$。比较两边各素因子的指数，就能消去 $e$。

这里 $P!$ 的指数很关键。例如 $W=24\cdot25=600$，虽然 $5!$ 整除 $600$，但 $v_5(600)=2$，而 $(5!)^2$ 不整除 $600$。因此 $600$ 的所有正整数次幂都被一次排除了。

论文第 2–4 节把上述整除条件与 [OpenAI 的循环高度定理](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal)结合，得到右端点上界 $n\le 10^{10000}$。在这么大的范围里，如何把可能的区间缩减到三个？

- 当 $97528\le n\le 10^{10000}$ 时，我们利用 $2$ 和 $3$ 在 $W$ 中的指数，通过同余条件成批排除区间。[核验证书](paper/revised/hickerson.tex#L1418-L1436)按区间长度和右端点把所有可能分成 2,549 个区段。[Lean 逐项核验](proof/README-zh.md#lean-核验了什么)这些区段是否覆盖整个范围，以及每个区段的排除论证是否成立。
- 当 $n\le 97527$ 时，只有[六个区间](paper/revised/hickerson.tex#L1441-L1498)满足较弱的条件 $P!\mid W$。[素因子指数之间的不等式](paper/revised/hickerson.tex#L1509-L1521)可排除其中三个，包括 $[24,25]$。对剩下的三个区间，逐一解出各阶乘的重数，就得到上表。

## 阅读与复核

- **读论文**　推荐阅读[修订稿](paper/revised/hickerson.pdf)或[修订稿源码](paper/revised/hickerson.tex)。定理 1.1、表 1、推论 1.2 和推论 1.3 与[首发稿](paper/hickerson.pdf)编号相同。[47 项 Lean 声明索引](proof/paper-index.md)沿用首发稿的编号，修订稿第 7 节说明两版的对应关系。[证明结构](proof/proof-map.md)列出各项依赖。
- **看核验结果**　[Palomar 登记版 v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1) 对应[九条命题](proof/README-zh.md#palomar-核验)，包括[区间分类](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L10-L21)、[全部四组解](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L38-L42)及[最大值 $n=16$](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L70-L74)。
- **自己复核**　[中文指南](proof/README-zh.md#复核)分别说明如何构建原版 Lean 证明和用 Python 独立复核数值。在仓库根目录用 Python 3.10 或更高版本运行 `python -B -X utf8 scripts/check.py --full`，可以核对校验清单并重算数值结果。

## 相关工作

据 Rahil Banthia 的[项目说明](https://github.com/anotb/power-factorials/blob/1b606baed5955b9d5745c8fdf4b71773db655d6c/README.md#L68-L72)，他在 Xiao 于 12 月 20 日公开成果后开始研究这一问题，独立证明了四组解的完备性。他写道，与 Xiao 的结果进行比较，促使他进一步研究任意次幂。他的[后续论文](https://github.com/anotb/power-factorials/blob/1b606baed5955b9d5745c8fdf4b71773db655d6c/paper/powers.tex#L36-L59)引用了本文的定理 1.1 和推论 1.3，并证明去掉重数条件后，即使允许 $e$ 变化，可能的 $n$ 仍然只有有限多个。推论 1.3 给出的精确计数公式以该重数条件为前提。

## 如何引用

两份预印稿对应同一项研究，请引用实际使用的版本。Palomar 登记涵盖核验指南中列出的 Lean 命题。

- **修订稿**　Chufeng Xiao, [*A proof and generalization of Hickerson’s conjecture on products of factorials*](paper/revised/hickerson.pdf)，2026 年。修订稿扩充了证明说明，保留原有分类结论。引用时请注明所用提交号。
- **首发稿**　Chufeng Xiao, [*Hickerson’s conjecture and products of consecutive composite integers*](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/paper/hickerson.pdf)，2026 年 12 月 20 日。
- **原始软件**　Chufeng Xiao, *hickerson-lean — a Lean 4 formalization of Hickerson’s conjecture*, v1.0.0, Zenodo, 2026。版本 DOI 为 [10.5281/zenodo.25453933](https://doi.org/10.5281/zenodo.25453933)。[项目 DOI](https://doi.org/10.5281/zenodo.25453932) 涵盖各归档版本。使用其他版本时请注明提交号，详见 [CITATION.cff](CITATION.cff)。
- **经核验的形式化证明**　Chufeng Xiao, *A proof and generalization of Hickerson’s conjecture on products of factorials*, [PALOMAR-2026-12-24-000190, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1)，2026 年 12 月 24 日，提交 [`d37238ba`](https://github.com/xiaocf0610/hickerson-lean/tree/d37238ba0ed0a95c1abd5b8a01bedc886091d2af)。

## 致谢与许可

在数学推导、证明的 Lean 形式化以及论文的撰写与审读中，我们通过 OpenAI Codex 广泛使用了 GPT-6.3 Astra。

另见[原创代码许可](LICENSE)和[各类材料的许可范围](LICENSING.md)。
