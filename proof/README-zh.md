# Hickerson 猜想与连续合数乘积的 Lean 证明

本目录对应英文论文 *Hickerson’s conjecture and products of consecutive composite integers*。先看 [论文逐节索引](paper-index.md) 中的文件链接和行号，再按 [证明结构](proof-map.md) 核对各部分所用的引理。`VERIFICATION.txt` 保留原工作标题和构建日志。

## 先看命题

从项目根目录打开 `formal/upstream/Hickerson/Audit.lean`。以下三条命题的类型只使用 Lean 和 Mathlib 的通用定义，便于与论文逐项核对。

| 定理 | 核验内容 |
| --- | --- |
| `Hickerson.Paper.intervals` | 以阶乘商定义连续合数乘积。有限非负实系数赋值解、存在一个正整数幂分解、端点长度属于三组特例这三个条件等价。三组特例的每个正整数幂都可分解。 |
| `Hickerson.Paper.four` | 在阶乘下标至少为 2、按非增序排列、最大下标小于 n−1 的约定下，全部解恰为 (9,[7,3,3,2])、(10,[7,6])、(10,[7,5,3])、(16,[14,5,2])。 |
| `Hickerson.Paper.count` | 最大下标不超过 n−2 且至少出现 e 次时，对所有 n 合计，(n!)^e 的这类有序代表共 ⌊e/2⌋+e+3 个。 |

完整分解表、最大下标恰好出现 e 次及其余推论见 `formal/upstream/Hickerson/Final.lean`。其中 `Hickerson.Final.main` 是论文主定理，`Hickerson.Final.power_iff` 允许任意排列。`Hickerson.Final.erdos_373` 给出通常按非增序表述的有限性结论。

## 证明和检查范围

- `External.lean` 从 OpenAI 的谱不等式与局部桥接定理构造 `cyclicHeight`。`Hexagonal.lean` 证明任意 q > 1 的单点六角情形。`PointGlobal.lean` 完成此处代数点所需的特化。
- `RealWindow.lean` 直接对原来给定的实系数解证明质量公式及强化整除。`CutoffStrong.lean` 在大范围排除之前，把 97527 < n ≤ 10^10000 时的长度上界从 19 改进到 14。全量计算仍检查到 19。
- 权重引理的尾项采用七项取整估计。大区间计算在 Lean 中重新验证覆盖与余数排除的每组数据。Python 承担调度和生成候选数据，主定理无需相信 Python 计算结果。
- 26 条结论的公理依赖均限于 `propext`、`Classical.choice`、`Quot.sound`。另用同版本 `leanchecker` 从已编译的导入环境重放六个模块，具体清单见 `VERIFICATION.txt`。
- 这里核验的是数学命题及其证明。文献优先权、论文文字与探索性程序的每一步不在 Lean 的验证范围内。

## 复核

从解压后的 `hickerson-lean` 目录运行。用 Python 3.10 或更高版本，不使用优化选项。仅复核数值计算时，第一条命令就足够。第二条命令还会重新生成清单并在内存中逐项比较。两者都不需要安装 Lean。

```text
python -B -X utf8 crosscheck.py
python -B -X utf8 crosscheck.py --regenerate
```

[日志](logs/crosscheck.txt) 记录了附加重算的通过结果。`small.py` 对分解公式只抽验至 e = 32。所有正整数幂的结论由正文和 Lean 证明给出。

从源码复核全部数学证明时，准备 Git、Python 和 Lean 4.34.1。按 [英文说明](README.md) 将 `HICKERSON_LEAN_BIN` 指到包含 Lean 和 Lake 的目录，再运行下列命令。新环境首次准备 Mathlib 及其缓存需要联网。建议解压到短路径，预留数十 GB 磁盘空间。

```text
python -B -X utf8 formal/bootstrap.py
python -B -X utf8 -u formal/verify.py --jobs 2
```

通过时末行是 `Completed the Lean build and certificate audits.` 。内存紧张可用 `--jobs 1`。已有工作目录会复用成功的编译结果。源码包没有预编译的 Lean 对象。另可在构建后运行 `python -B -X utf8 formal/replay.py`，从已编译的导入环境重放六个指定模块。该重放仍使用 Lean 内核。

第 4 节表 3 中的 14 是解析估计给出的上界。第 5 节仍核对到 19，其中 15 到 19 的赋值区域已经为空。8,860 次命中按清单计数，去重后是 8,859 对。Lean 通过验证覆盖和排除两部分使用同一组参数来保证没有遗漏，结论不依赖 Python 程序正确。
