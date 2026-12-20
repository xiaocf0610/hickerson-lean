# Hickerson 猜想与连续合数乘积

[英文论文](paper/hickerson.pdf) · [TeX 源码](paper/hickerson.tex) · [Lean 定理](proof/formal/upstream/Hickerson/Audit.lean) · [逐节索引](proof/paper-index.md) · [复现说明](proof/README-zh.md) · [English](README.md)

把至少两个连续合数相乘得到 $W$。什么时候存在正整数 $e$，使得 $W^e$ 可以写成若干个阶乘的乘积？

**恰好有三个这样的区间。** 对每个区间，所有正整数幂都可分解，而且可以列出每一种分解。本文采用下标至少为 2 的阶乘，允许重复，忽略排列顺序。

| 区间 | $W$ | $W^e$ 的全部分解 | 整数参数 |
| --- | ---: | --- | --- |
| $[8,9]$ | 72 | $(2!)^{e-2j}(3!)^{2e-j}(4!)^j$ | $0\le j\le\lfloor e/2\rfloor$ |
| $[8,10]$ | 720 | $(3!)^{e-j}(5!)^{e-j}(6!)^j$ | $0\le j\le e$ |
| $[15,16]$ | 240 | $(2!)^e(5!)^e$ | 唯一 |

论文定理 1.1 还给出等价条件。若把每个正整数写成它在所有素数处的赋值向量，那么 $W$ 的向量恰好可以由有限多个阶乘的向量作非负实线性组合得到。

## 四组等式

考虑 $n!=a_1!\cdots a_k!$，要求 $n-1>a_1\ge\cdots\ge a_k\ge2$。约去 $a_1!$ 后，左边余下至少两个连续整数，其中不可能有素数。取表中的 $e=1$，得到全部四组等式。

$$
\begin{aligned}
9!  &= 7!\,(3!)^2\,2!,\\
10! &= 7!\,6!,\\
10! &= 7!\,5!\,3!,\\
16! &= 14!\,5!\,2!.
\end{aligned}
$$

对于 $(n!)^e$，若最大下标不超过 $n-2$ 且**至少出现 $e$ 次**，它就恰好出现 $e$ 次。对所有 $n$ 合计，这类分解共有 $\lfloor e/2\rfloor+e+3$ 个。

## 从论文到 Lean

建议从 [`Paper.four`](proof/formal/upstream/Hickerson/Audit.lean#L43) 开始。该定理直接把解集写成等于一个显式的四元素集合。下表中的声明均位于 `Hickerson` 命名空间。

| 结果 | 源码 |
| --- | --- |
| 三个区间和三种等价条件 | [`Paper.intervals`](proof/formal/upstream/Hickerson/Audit.lean#L17) |
| 任意正整数幂的全部分解 | [`Final.power_iff`](proof/formal/upstream/Hickerson/Final.lean#L60) |
| 最大下标的重数和总计数 | [`Final.repeated`](proof/formal/upstream/Hickerson/Final.lean#L96) 和 [`Paper.count`](proof/formal/upstream/Hickerson/Audit.lean#L49) |
| 全局高度定理和六角特化 | [`cyclicHeight`](proof/formal/upstream/Hickerson/External.lean#L15) 和 [`Paper.hexagonal`](proof/formal/upstream/Hickerson/Audit.lean#L56) |

[逐节索引](proof/paper-index.md) 将论文中的命题、公式和表格定位到 47 个 Lean 声明。[证明结构](proof/proof-map.md) 按数学依赖解释各部分的关系。文献比较和相关工作的范围见论文第 1 节。

## 证明思路

1. 记 $P$ 为 $W$ 的最大素因子。通过计算下标至少为 $P$ 的阶乘所占的系数总和，可得 $(P!)^{v_P(W)}\mid W$。这个条件与幂次无关。
2. 对相邻整数的两种次序分别应用循环高度不等式，再用七项取整估计控制素数权重。得到端点上界 $10^{10000}$。端点超过 97,527 时，长度不超过 14。
3. 用 2 和 3 处的赋值把问题化成同余条件。证明在 2,549 个区段上核对覆盖和余数排除。计算保留了初步上界 19，其中长度 15 到 19 的赋值区域已空。
4. 小范围只有六个区间通过 $P!\mid W$ 的筛选。赋值不等式排除其中三个，剩余三个给出上表。

高度输入来自固定版本的 [OpenAI 数学仓库](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal)。本项目在 Lean 内推导出距离为 1 或 2 时使用的数值估计。与 Hotta 方法的关系见论文第 2 节。

## 如何复核

从仓库根目录运行，需 Python 3.10 或更新版本及标准库。第一条命令检查文件校验值、源码链接、局部估计、权重和小范围。第二条命令还会运行大范围排除并重新生成全部清单。

```sh
python -B -X utf8 scripts/check.py
python -B -X utf8 scripts/check.py --full
```

要复核完整的 Lean 证明，按 [安装说明](proof/README.md#reproduce-a-check) 准备 Git、Lean 4.34.1 和 Lake，并设置 `HICKERSON_LEAN_BIN`。然后运行下面的命令。首次获取固定版本的 Mathlib 及缓存需要联网。

```sh
cd proof
python -B -X utf8 formal/bootstrap.py
python -B -X utf8 -u formal/verify.py --jobs 2
```

[构建记录](proof/VERIFICATION.txt) 涵盖 122 个项目模块和 798 个上游模块。[公理审计](proof/formal/upstream/Hickerson/Audit.lean#L65) 对 26 个声明检查传递依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。[Python 数值复核](proof/logs/crosscheck.txt) 单独记录。仓库自动检查负责文件一致性及数值检验，完整 Lean 构建另按上面的命令运行。

## 署名、引用与许可

论文采用匿名审阅格式。OpenAI Codex 参与了数学推导、查新、计算、Lean 形式化、审读和写作。复现验证不需要语言模型。详情和相关文献见论文。

原创 Lean 和 Python 代码使用 [Apache-2.0](LICENSE)。上游代码、论文、文档和独立数据的许可范围见 [许可说明](LICENSING.md)。[引用元数据](CITATION.cff) 以项目贡献者统称标注软件，论文继续匿名。引用本稿时请注明论文标题和所核对的提交版本。
