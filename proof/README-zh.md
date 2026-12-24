# 如何复核 Hickerson 猜想的 Lean 证明

[English](README.md) · [Palomar 核验](#palomar-核验) · [论文逐节索引](paper-index.md) · [证明结构](proof-map.md) · [构建证明](#复核) · [独立核对数值](#独立核对数值)

这是论文 *Hickerson’s conjecture and products of consecutive composite integers* 的证明包。想知道 Lean 证明了什么，可以直接阅读定理陈述。想亲自复核，可以用 Lean 检查适用于所有正整数次幂的证明，也可以单独用 Python 重算论文中的数值结果。

## 从四组解读起

先看 [`Hickerson.Paper.four`](formal/upstream/Hickerson/Audit.lean#L43)。这条定理说两个集合相等。左边是满足 $n!=a_1!\cdots a_k!$ 且 $n-2\ge a_1\ge\cdots\ge a_k\ge2$ 的全部解。右边明列四组解。例如，`(10,[7,5,3])` 表示 $10!=7!\cdot 5!\cdot 3!$。下标按非增序排列，允许重复，因子调换顺序只算一种分解。

[逐节索引](paper-index.md)和[证明结构](proof-map.md)可用于追溯本目录中的证明。[`Final.main`](formal/upstream/Hickerson/Final.lean#L53) 汇总了推出这四组解的分类定理。

## Palomar 核验

Chufeng Xiao 于 2026 年 12 月 24 日在 [Palomar 登记的 v1 版本](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1)涵盖九条命题，题名为 *A proof and generalization of Hickerson’s conjecture on products of factorials*。[登记版源码](https://github.com/xiaocf0610/hickerson-lean/tree/d37238ba0ed0a95c1abd5b8a01bedc886091d2af)使用 Lean 4.35.0-rc2。下方的复核步骤适用于本目录中的 Lean 4.34.1 原版证明。

[`Challenge.lean`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean) 给出待核验的陈述，证明位置用 `sorry` 占位。[`Solution.lean`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean) 给出对应证明。[核验配置](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/comparator.json)列出 `Hickerson.Registry` 命名空间下的九条命题，只允许使用 `propext`、`Classical.choice` 和 `Quot.sound` 三条公理。

[本次核验](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51399193354)已通过。[核验报告](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-24-000190-v1/085c282384d094e727011d49c25360aaa38dc8a92a1999266fd755f320c9c6d7/mechanical-report.json)记录了 Lean 内核、con-ron 和 NanoDa 各自接受证明的结果。[登记数据](https://data.palomar-registry.org/entries/PALOMAR-2026-12-24-000190-v1.json)提供两个 Lean 文件及报告的 SHA-256 校验值。核验范围是形式化命题及其证明，不涉及成果优先权或论文行文的评审。

表中 $W$ 表示至少两个连续整数的乘积，其中每个整数都是合数。推论 1.3 讨论 $(n!)^e$ 的分解，要求 $e$ 为正整数，所有阶乘下标都在 $[2,n-2]$ 内。第三列链接到原版 `Hickerson` 命名空间下的相应声明。

| 登记命题 | Palomar v1 | 原版 Lean 源码 | 结论 |
| --- | --- | --- | --- |
| [`intervals`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L31) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L10) | [`Paper.intervals`](formal/upstream/Hickerson/Audit.lean#L17) | 定理 1.1。素因子指数向量条件、存在可分解的正整数次幂、区间属于所列三个区间，这三个条件等价。每个入选区间的所有正整数次幂都可分解。 |
| [`power_table`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L47) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L23) | [`Final.power_iff`](formal/upstream/Hickerson/Final.lean#L60) | 表 1。对每个正整数 $e$，表中的公式给出 $W^e$ 的全部分解，允许任意排列。 |
| [`four`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L65) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L38) | [`Paper.four`](formal/upstream/Hickerson/Audit.lean#L43) | 推论 1.2。用 $n$ 和按非增序排列的下标列表表示一组解，解集恰好包含所列四组解。 |
| [`repeated`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L73) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L44) | [`Final.repeated`](formal/upstream/Hickerson/Final.lean#L96) | 推论 1.3。若最大下标 $b$ 至少出现 $e$ 次，它就恰好出现 $e$ 次。 |
| [`repeated_pairs`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L83) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L52) | [`Final.repeated_pairs`](formal/upstream/Hickerson/Final.lean#L91) | 推论 1.3。在上述条件下，每个幂次对应的 $(n,b)$ 恰为 $(9,7),(10,7),(16,14)$。 |
| [`count`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L92) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L59) | [`Paper.count`](formal/upstream/Hickerson/Audit.lean#L49) | 推论 1.3。固定 $e$ 后，在上述条件下，所有 $n$ 合计有 $\lfloor e/2\rfloor+e+3$ 种分解。 |
| [`erdos_373`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L99) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L65) | [`Final.erdos_373`](formal/upstream/Hickerson/Final.lean#L71) | Erdős 第 373 题。$e=1$ 时解集有限。 |
| [`maximal_solution`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L105) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L70) | [`Final.maximal_solution`](formal/upstream/Hickerson/Final.lean#L74) | $e=1$ 时最大的 $n$ 为 $16$，由 $16!=14!\cdot 5!\cdot 2!$ 取到。 |
| [`suranyi`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L112) | [证明](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L76) | [`Final.suranyi`](formal/upstream/Hickerson/Final.lean#L78) | Surányi 猜想。设 $n>1$、$2\le b\le a$ 且 $a+1\ne n$，方程 $n!=a!\cdot b!$ 的解只有 $(10,7,6)$。 |

## 复核

**请先进入同时含有 `formal/` 和 `crosscheck.py` 的目录。** 如果下载的是整个仓库，请在仓库根目录执行 `cd proof`。如果拿到的是独立证明包，进入这份说明所在的目录即可。下文所有命令都在这里运行。

两种复核方式可以独立运行，都使用 Python 3.10 或更高版本及其标准库。请保持断言开启，勿用 `-O` 或 `-OO`。如果本机的命令是 `python3`，请用它替换下文的 `python`。

### 构建完整的 Lean 证明

准备 64 位系统、Git 和包含 Lake 的 Lean 4.34.1。已有构建记录来自一台配有 32 GiB 内存的 Windows 电脑。建议在 Windows 上选择较短的解压路径，并为依赖和构建文件预留数十 GB 磁盘空间。

把 `HICKERSON_LEAN_BIN` 设为同时包含 `lean` 和 `lake` 的目录的绝对路径。如果使用 elan，按终端类型选择下面一组命令。

**PowerShell**

```powershell
$prefix = lean +leanprover/lean4:v4.34.1 --print-prefix
$env:HICKERSON_LEAN_BIN = Join-Path $prefix 'bin'
```

**POSIX shell**（目前只在 Windows 上实测过构建流程）

```sh
export HICKERSON_LEAN_BIN="$(lean +leanprover/lean4:v4.34.1 --print-prefix)/bin"
```

随后在同一个终端依次运行

```sh
python -B -X utf8 formal/bootstrap.py
python -B -X utf8 -u formal/verify.py --jobs 2
```

第一条命令首次运行时需要联网，将固定版本的 Mathlib、依赖和缓存下载到 `tmp/lean-install/`。第二条命令编译证明，检查有限计算的证书和公理依赖。如果内存紧张，可改用 `--jobs 1`。成功时末行显示

```text
Completed the Lean build and certificate audits.
```

<details>
<summary>从头构建、仅检查源码和可选的内核重放</summary>

证明包不含预编译的 Lean 文件。再次运行时，脚本会复用此前成功的编译结果。若要从头构建，请使用新解压的副本。如果用 `HICKERSON_VENDOR` 替代默认的 `tmp/lean-install/`，请在运行 `bootstrap.py` 前指定一个新的绝对路径。验证和重放期间请保持两个环境变量不变。

- 在 `verify.py` 的命令后加 `--force`，可重新编译本项目和随附的 OpenAI 模块。这时本项目的模块按顺序逐个编译。
- 环境准备好后，运行 `python -B -X utf8 formal/verify.py --sources`，可检查版本、[证明包校验值](SHA256SUMS)和源码，跳过证明编译。
- 构建成功后，可运行 `python -B -X utf8 formal/replay.py`。Lean 4.34.1 自带的 `leanchecker` 从已编译的导入环境重放六个模块，包括 `Hickerson.Final` 和 `Hickerson.Audit`。这一步使用与构建时相同的 Lean 内核。

</details>

### 独立核对数值

只需 Python 3.10 或更高版本，可离线运行。请在 `crosscheck.py` 所在目录执行，整仓下载时即为 `proof/`。目录和 Python 选项见[复核说明](#复核)。

```sh
python -B -X utf8 crosscheck.py
```

如果还希望重新生成全部 2,549 个区段和模数清单，可直接改用 `python -B -X utf8 crosscheck.py --regenerate`。程序在内存中重算并逐项比对 [`bands.jsonl`](output/submission/verification/bands.jsonl)，保留原文件。两种运行方式成功时都以 `All numerical checks passed.` 结束。[示例日志](logs/crosscheck.txt)包含重新生成清单的步骤。

[数值程序](output/submission/verification)分别核对[局部估计](logs/check-local.txt)、[端点和长度上界](logs/check-bounds.txt)、[大范围排除](logs/check-large.txt)及[小范围枚举](logs/check-small.txt)。[重新生成清单](logs/check-make_plan.txt)会再次搜索可用的模数组合。`small.py` 对分解公式的抽验只到 $e=32$。任意正整数次幂的结论由 Lean 证明。

<details>
<summary>怎样读大范围排除的日志</summary>

- 开头三条 `Missing list` 消息来自[每次故意删去一个清单的测试](output/submission/verification/large.py#L269)，表明程序按预期发现了覆盖缺口。
- 当右端点超过 97,527 时，[解析估计](formal/upstream/Hickerson/Final.lean#L29)给出的长度上界为 14。证书保留了较早的上界 19，长度 15 到 19 都无需再做余数检验。
- 8,860 次命中按清单中的出现次数计，去重后为 8,859 对。11,627,502 个部分和按原始清单各计一次，Lean 证明中另将三个较密集的区段细分。

</details>

## Lean 核验了什么

Python 生成证书数据并调度构建。对于 2 到 19 的每个区间长度，Lean 验证证书覆盖了从 $97528$ 到 $10^{10000}$ 的所有右端点，并排除这个范围内的全部解。[公理审计](formal/upstream/Hickerson/Audit.lean#L65)检查 26 个结论的传递依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。

[构建记录](VERIFICATION.txt)保留了早期工作标题，列出 Lean、[Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) 和 [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean) 的确切版本。所需的 798 个 OpenAI 模块已随包附在 `vendor/oai/lean/`，另有[上游许可](vendor/oai/lean/LICENSE)和[校验清单](formal/oai.sha256)。
