# Checking the Lean proof of Hickerson’s conjecture

[中文](README-zh.md) · [Palomar verification](#palomar-verification) · [Paper to Lean](paper-index.md) · [Proof map](proof-map.md) · [Build the proof](#reproduce-a-check) · [Check the numbers](#independent-numerical-checks)

This is the proof supplement to *Hickerson’s conjecture and products of consecutive composite integers*. You can read the theorem statements directly in the source. Lean checks the proof for all positive exponents. A separate Python program reproduces the numerical parts of the paper.

## Reading the theorem statements

Start with [`Hickerson.Paper.four`](formal/upstream/Hickerson/Audit.lean#L43). It states that two sets are equal. The left side describes every solution of $n!=a_1!\cdots a_k!$ with $n-2\ge a_1\ge\cdots\ge a_k\ge2$. The right side lists exactly four pairs. For example, `(10,[7,5,3])` means $10!=7!\cdot 5!\cdot 3!$. Sorting the indices counts each factorization once and allows repeated factors.

The [section index](paper-index.md) and [proof map](proof-map.md) trace the proof in this directory. [`Final.main`](formal/upstream/Hickerson/Final.lean#L53) assembles the classification from which the four solutions follow.

## Palomar verification

Chufeng Xiao’s [Palomar entry, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1), registered on 24 December 2026, covers nine statements under the title *A proof and generalization of Hickerson’s conjecture on products of factorials*. The [registered commit](https://github.com/xiaocf0610/hickerson-lean/tree/d37238ba0ed0a95c1abd5b8a01bedc886091d2af) uses Lean 4.35.0-rc2. The reproduction instructions below use the original Lean 4.34.1 development in this directory.

[`Challenge.lean`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean) specifies the statements with `sorry` placeholders. [`Solution.lean`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean) supplies their proofs. The [comparison configuration](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/comparator.json) lists the nine names under `Hickerson.Registry` and permits only `propext`, `Classical.choice` and `Quot.sound`.

The [verification run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/51399193354) passed. The [mechanical report](https://data.palomar-registry.org/evidence/PALOMAR-2026-12-24-000190-v1/085c282384d094e727011d49c25360aaa38dc8a92a1999266fd755f320c9c6d7/mechanical-report.json) records acceptance by Lean’s kernel, con-ron and NanoDa. The [registry metadata](https://data.palomar-registry.org/entries/PALOMAR-2026-12-24-000190-v1.json) includes SHA-256 digests for both Lean files and the report. These checks concern the formal statements and their proofs. They do not evaluate priority or the exposition of the paper.

In the table, $W$ is the product of at least two consecutive integers, all composite. For the results on $(n!)^e$ in Corollary 1.3, $e$ is positive and every index lies in $[2,n-2]$. The third column links to the original declarations in the `Hickerson` namespace.

| Registered statement | Palomar v1 | Original Lean source | Result |
| --- | --- | --- | --- |
| [`intervals`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L31) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L10) | [`Paper.intervals`](formal/upstream/Hickerson/Audit.lean#L17) | Theorem 1.1. The valuation criterion, existence at some positive exponent and the three-interval list are equivalent. Every positive exponent works on each listed interval. |
| [`power_table`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L47) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L23) | [`Final.power_iff`](formal/upstream/Hickerson/Final.lean#L60) | Table 1. For every positive $e$, the formulas give all factorizations of $W^e$ up to permutation. |
| [`four`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L65) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L38) | [`Paper.four`](formal/upstream/Hickerson/Audit.lean#L43) | Corollary 1.2. The solution set is exactly the four listed pairs of $n$ and a sorted list of indices. |
| [`repeated`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L73) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L44) | [`Final.repeated`](formal/upstream/Hickerson/Final.lean#L96) | Corollary 1.3. If the largest index $b$ occurs at least $e$ times, it occurs exactly $e$ times. |
| [`repeated_pairs`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L83) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L52) | [`Final.repeated_pairs`](formal/upstream/Hickerson/Final.lean#L91) | Corollary 1.3. Under that condition the possible $(n,b)$ at each $e$ are exactly $(9,7),(10,7),(16,14)$. |
| [`count`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L92) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L59) | [`Paper.count`](formal/upstream/Hickerson/Audit.lean#L49) | Corollary 1.3. At fixed $e$, the total over all $n$ under that condition is $\lfloor e/2\rfloor+e+3$. |
| [`erdos_373`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L99) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L65) | [`Final.erdos_373`](formal/upstream/Hickerson/Final.lean#L71) | Erdős problem 373. At $e=1$ the solution set is finite. |
| [`maximal_solution`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L105) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L70) | [`Final.maximal_solution`](formal/upstream/Hickerson/Final.lean#L74) | The largest possible $n$ at $e=1$ is $16$, attained by $16!=14!\cdot 5!\cdot 2!$. |
| [`suranyi`](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Challenge.lean#L112) | [Proof](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L76) | [`Final.suranyi`](formal/upstream/Hickerson/Final.lean#L78) | Surányi’s conjecture. For $n>1$, $2\le b\le a$ and $a+1\ne n$, the only solution of $n!=a!\cdot b!$ is $(10,7,6)$. |

## Reproduce a check

**Start in the directory containing both `formal/` and `crosscheck.py`.** In the full repository, run `cd proof` from the repository root. If you have the standalone supplement, open the directory containing this README. Run all commands below there.

Both checks require Python 3.10 or later. The scripts use only the standard library. Leave assertions enabled by omitting `-O` and `-OO`. If your Python command is `python3`, substitute it for `python` throughout. The two checks can be run independently.

### Full Lean proof

Use a 64-bit system, Git and Lean 4.34.1 including Lake. The recorded build ran on Windows with 32 GiB of RAM. Choose a short path on Windows and allow several tens of gigabytes of disk space.

Set `HICKERSON_LEAN_BIN` to the absolute path of the directory containing `lean` and `lake`. If you use elan, choose the command for your shell.

**PowerShell**

```powershell
$prefix = lean +leanprover/lean4:v4.34.1 --print-prefix
$env:HICKERSON_LEAN_BIN = Join-Path $prefix 'bin'
```

**POSIX shell** (the build has only been tested on Windows)

```sh
export HICKERSON_LEAN_BIN="$(lean +leanprover/lean4:v4.34.1 --print-prefix)/bin"
```

In the same terminal, run the following commands in order.

```sh
python -B -X utf8 formal/bootstrap.py
python -B -X utf8 -u formal/verify.py --jobs 2
```

The first command downloads the pinned Mathlib revision, its dependencies and cache into `tmp/lean-install/`. The second compiles the proofs and checks the finite certificates and axiom report. If memory is tight, use `--jobs 1`. A successful build ends with

```text
Completed the Lean build and certificate audits.
```

<details>
<summary>Fresh builds, source checks and optional kernel replay</summary>

The supplement ships without compiled Lean objects. Later runs reuse successful compilations. For a clean build, start with a fresh copy. If you set `HICKERSON_VENDOR` to override `tmp/lean-install/`, choose a new absolute path before running `bootstrap.py`. Keep both environment variables unchanged for verification and replay.

- Add `--force` to `verify.py` to recompile the project and the bundled OpenAI modules. The local modules then compile serially.
- After setup, run `python -B -X utf8 formal/verify.py --sources` to check versions, [package checksums](SHA256SUMS) and sources without compiling the proof.
- After a successful build, run `python -B -X utf8 formal/replay.py`. The bundled `leanchecker` in Lean 4.34.1 replays six selected modules from their compiled imports, including `Hickerson.Final` and `Hickerson.Audit`. This uses the same Lean kernel.

</details>

### Independent numerical checks

This check works offline with Python 3.10 or later. Run it in the directory containing `crosscheck.py`, which is `proof/` in the full repository. Follow the [setup notes](#reproduce-a-check) for the working directory and Python options.

```sh
python -B -X utf8 crosscheck.py
```

To also reconstruct the 2,549 bands and their lists of moduli in memory, run `python -B -X utf8 crosscheck.py --regenerate` instead. It compares the regenerated data with [`bands.jsonl`](output/submission/verification/bands.jsonl) and leaves the supplied file unchanged. Both commands finish with `All numerical checks passed.` on success. The [sample run](logs/crosscheck.txt) includes regeneration.

The [numerical programs](output/submission/verification) check the [local estimates](logs/check-local.txt), [endpoint and length bounds](logs/check-bounds.txt), [large intervals](logs/check-large.txt) and [small intervals](logs/check-small.txt). The extra [regeneration step](logs/check-make_plan.txt) repeats the search for the lists. The check of the multiplicity formulas in `small.py` samples exponents through 32. Lean proves the formulas for every positive exponent.

<details>
<summary>Reading the large-range log</summary>

- The first three `Missing list` messages come from [deliberately omitting one list at a time](output/submission/verification/large.py#L269) to confirm that the coverage check detects the gap.
- Above 97,527 the [analytic bound](formal/upstream/Hickerson/Final.lean#L29) on the length is 14. The certificate retains the earlier bound of 19. Lengths 15 through 19 require no residue tests.
- The 8,860 matches count occurrences across lists, giving 8,859 distinct pairs. The 11,627,502 partial sums count each original list once, before Lean splits three dense bands.

</details>

## What the build verifies

Python prepares the certificate data and runs the build. For each length from 2 to 19, Lean verifies that the certificates cover every right endpoint from $97528$ to $10^{10000}$ and exclude all solutions in that range. The [axiom audit](formal/upstream/Hickerson/Audit.lean#L65) permits only `propext`, `Classical.choice` and `Quot.sound` in the dependencies of 26 results.

The [build record](VERIFICATION.txt) retains the earlier working title. It identifies the exact Lean version and the revisions of [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). The supplement includes the 798 required OpenAI modules under `vendor/oai/lean/`, with their [license](vendor/oai/lean/LICENSE) and [checksums](formal/oai.sha256).
