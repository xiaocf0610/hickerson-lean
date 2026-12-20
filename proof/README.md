# Hickerson’s conjecture and products of consecutive composite integers

This is the Lean 4 formalization of the interval classification, its table of
all positive powers, and the two corollaries on factorial identities. The
source distribution includes the computational certificates and the required
portion of the OpenAI height proof. All commands below run from the top of
the unpacked distribution, the directory containing `formal/`.

## Where to begin

- [The paper index](paper-index.md) connects the numbered results and tables to declaration names, files and line numbers. [The proof map](proof-map.md) explains how the arguments fit together.
- [The verification record](VERIFICATION.txt) reports the Lean build and the additional replays. [The numerical check log](logs/crosscheck.txt) records a separate run using Python alone.
- [中文说明](README-zh.md) gives a short Chinese guide.

## Read the statements

Start with `formal/upstream/Hickerson/Audit.lean`. In the namespace
`Hickerson.Paper`, `intervals` states the three equivalent conditions using
a quotient of factorials, real coefficients and a finite set of indices.
`four` gives the following exact set, with the indices in decreasing order
and repetition allowed.

| n | List of indices |
| --- | --- |
| 9 | 7, 3, 3, 2 |
| 10 | 7, 6 |
| 10 | 7, 5, 3 |
| 16 | 14, 5, 2 |

For a positive exponent e, `count` counts sorted factorizations of (n!)^e
whose largest index is at most n − 2 and occurs at least e times. The count,
over all n, is ⌊e/2⌋ + e + 3. The statements of these three theorems use
only standard Lean and Mathlib terms.

`formal/upstream/Hickerson/Final.lean` contains the unconditional theorem
`Hickerson.Final.main` and the individual conclusions. `Final.power_iff`
includes the multiplicity table up to permutation, `Final.powers` gives
the sorted lists for the repeated-maximum corollary and `Final.erdos_373`
states finiteness. The list convention is defined locally in
`formal/Hickerson/Conclusions.lean`. No external problem database is needed.

## Reproduce a check

Use a 64-bit system, Python 3.10 or later with its standard library, Git and
the official Lean 4.34.1 release, including Lake. On Windows, prefer a short
extraction path on a drive with room for the Mathlib cache. The development
build ran on Windows with 32 GiB of RAM. Both the upstream build and the
large integer checks can take substantial time. Allow for a working
directory of several tens of gigabytes.

With Lean 4.34.1 selected, set `HICKERSON_LEAN_BIN` to the directory
containing its Lean and Lake executables. With elan, for example, run the
following in PowerShell.

```powershell
$prefix = lean +leanprover/lean4:v4.34.1 --print-prefix
$env:HICKERSON_LEAN_BIN = Join-Path $prefix 'bin'
python -B -X utf8 formal/bootstrap.py
python -B -X utf8 -u formal/verify.py --jobs 2
```

The equivalent toolchain selection in a POSIX shell is

```sh
export HICKERSON_LEAN_BIN="$(lean +leanprover/lean4:v4.34.1 --print-prefix)/bin"
python3 -B -X utf8 formal/bootstrap.py
python3 -B -X utf8 -u formal/verify.py --jobs 2
```

Only the Windows build has been exercised here. For a less memory-intensive
build use `--jobs 1`. The scripts invoke Lean directly. `bootstrap.py` fetches
the pinned Mathlib revision and its cache into `tmp/lean-install/`. Set
`HICKERSON_VENDOR` to choose another working directory before bootstrapping.
Network access is only needed to obtain the toolchain, Mathlib and its
dependencies. The release contains the 798 required OpenAI modules under
`vendor/oai/lean/`.

`verify.py` first checks versions and source digests, then compiles the
upstream dependency graph, the arithmetic batches and the theorem files.
It checks the axiom report and independently audits the correspondence
with the finite data. A successful run ends with

```text
Completed the Lean build and certificate audits.
```

The release contains no precompiled Lean objects. In a working tree, the
scripts reuse successful compilations. Use a fresh extraction for a clean
build, or add `--force` to recompile all target modules and upstream
prerequisites. With `--force` the local modules run serially. The separate
command `python -B -X utf8 formal/verify.py --sources` checks versions and
source integrity only.

## Scope and trust

The proof uses Lean's kernel with the standard axioms `propext`,
`Classical.choice` and `Quot.sound`. The final audit rejects any other
axiom among the dependencies of 26 named results. The computations use
kernel reduction and ordinary proof terms. The finite search programs
provide data that are checked within Lean. The main theorem imports
neither the optional JSON correspondence audit nor a Python oracle.

- Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612), with the package revisions in its manifest.
- [OpenAI math](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean), selected unmodified files. See `vendor/oai/lean/LICENSE` and `formal/oai.sha256`.

See `proof-map.md` for the mathematical dependencies, changes of proof
method, and optional regeneration commands. `VERIFICATION.txt` and the
files in `logs/` record the development check.

After a successful build, `python -B -X utf8 formal/replay.py` runs
Lean's `leanchecker` on six selected modules, including the final
theorems. It replays each module from its compiled imports. This
supplementary check uses the same Lean kernel as the build. It does
not replay every dependency in a fresh environment.


## Check the numerical parts independently

From the same root, use Python 3.10 or later with assertions enabled. This path requires no Lean installation or network connection.

```text
python -B -X utf8 crosscheck.py
```

Add `--regenerate` to recreate the 2,549 bands and their power lists in memory and compare the records with the included data. This repeats the search for the lists. Neither command overwrites the supplied certificate. A successful run ends with `All numerical checks passed.`

The files under [output/submission/verification](output/submission/verification) use standard-library integer and rational arithmetic.

| Files | Purpose | Example run |
| --- | --- | --- |
| `local.py` | Section 2. Local gains, losses, logarithms and the global budget | [Log](logs/check-local.txt) |
| `bounds.py` | Section 4. Seven terms, 54 integer blocks, minimum slacks and the length table | [Log](logs/check-bounds.txt) |
| `large.py`, `bands.jsonl` | Section 5. Coverage, all partial sums and cofactor tests | [Log](logs/check-large.txt) |
| `small.py` | Section 6. Enumerate the small intervals and test the six surviving products | [Log](logs/check-small.txt) |
| `make_plan.py`, `exact.py`, `rational.py` | Section 7. Reconstruct the bands and lists | [Log](logs/check-make_plan.txt) |

The 11,627,502 partial sums count the original lists once. The proof subdivides three of the most densely populated bands. The 8,860 residue matches count list occurrences and correspond to 8,859 distinct pairs. The numerical experiment on the last three families in `small.py` tests exponents through 32 only. The proof of the formulas for every positive exponent is in the manuscript and in Lean.

## Versions and integrity

The filenames and SHA-256 values of the distributed files, excluding the manifest itself, are in `SHA256SUMS`. The command `formal/verify.py --sources` is run through Python after setting up the dependencies. It also verifies the package manifest. A SHA-256 match checks consistency with that manifest and makes no assertion about provenance. For a fresh build unpack into an empty directory and use a new dependency directory if you previously set `HICKERSON_VENDOR`.

The historical job log in `VERIFICATION.txt` retains the working title of the development. The Lean source files and finite input data used for this article have the same bytes. The paper index, revised documentation, numerical programs and their logs accompany them. The development used OpenAI Codex for mathematics, code and manuscript preparation as described in the paper. Verification uses no language model.
