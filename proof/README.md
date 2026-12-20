# Checking the Lean proof of Hickerson’s conjecture

[中文](README-zh.md) · [Paper to Lean](paper-index.md) · [Proof map](proof-map.md) · [Build the proof](#reproduce-a-check) · [Check the numbers](#independent-numerical-checks)

This is the proof supplement to *Hickerson’s conjecture and products of consecutive composite integers*. You can read the theorem statements directly in the source. Lean checks the proof for all positive exponents. A separate Python program reproduces the numerical parts of the paper.

## Reading the theorem statements

Start with [`Hickerson.Paper.four`](formal/upstream/Hickerson/Audit.lean#L43). It states that two sets are equal. The left side describes every solution of $n!=a_1!\cdots a_k!$ with $n-2\ge a_1\ge\cdots\ge a_k\ge2$. The right side lists exactly four pairs. For example, `(10,[7,5,3])` means $10!=7!\cdot 5!\cdot 3!$. Sorting the indices counts each factorization once and allows repeated factors.

To check how the stronger result implies this list, let $W=n!/(n-d)!$ be the product of $d\ge2$ consecutive integers ending at $n$, all composite. The names below are in the `Hickerson` namespace.

| In the paper | What to look for in Lean |
| --- | --- |
| Theorem 1.1 | [`Paper.intervals`](formal/upstream/Hickerson/Audit.lean#L17) equates a condition on prime valuations with the existence of a factorization of some positive power of $W$ into factorials. Exactly three pairs $(n,d)$ qualify, namely $(9,2)$, $(10,3)$ and $(16,2)$. Each works for every positive exponent. |
| Table 1 | [`Final.power_iff`](formal/upstream/Hickerson/Final.lean#L60) gives all factorizations of $W^e$ up to permutation. Set $e=1$ and multiply back by $(n-d)!$ to recover the four identities. |
| Corollary 1.3 | In a factorization of $(n!)^e$, suppose the largest index is at most $n-2$ and occurs at least $e$ times. [`Final.repeated`](formal/upstream/Hickerson/Final.lean#L96) shows that it occurs exactly $e$ times. [`Paper.count`](formal/upstream/Hickerson/Audit.lean#L49) counts $\lfloor e/2\rfloor+e+3$ such factorizations over all $n$. |

[`Final.main`](formal/upstream/Hickerson/Final.lean#L53) assembles the proof. [`Final.erdos_373`](formal/upstream/Hickerson/Final.lean#L71) gives the finiteness result. Follow the [section index](paper-index.md) to compare individual statements with the paper or the [proof map](proof-map.md) to trace their dependencies.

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

For the large range, Lean checks both that the certificates cover every case and that each case is excluded. Python helps generate data and run the build. The main theorem does not require trusting the Python results. The [axiom audit](formal/upstream/Hickerson/Audit.lean#L65) permits only `propext`, `Classical.choice` and `Quot.sound` in the dependencies of 26 results.

The [build record](VERIFICATION.txt) retains the earlier working title. It identifies the exact Lean version and the revisions of [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean). The supplement includes the 798 required OpenAI modules under `vendor/oai/lean/`, with their [license](vendor/oai/lean/LICENSE) and [checksums](formal/oai.sha256).

OpenAI Codex (GPT-6.3 Astra) contributed to the mathematical arguments, Lean formalization, review and writing. Verification requires no language model.
