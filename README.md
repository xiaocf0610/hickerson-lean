# Hickerson’s conjecture and products of consecutive composite integers

[Paper · PDF](paper/hickerson.pdf) · [TeX source](paper/hickerson.tex) · [Theorem statements](proof/formal/upstream/Hickerson/Audit.lean) · [Paper to Lean](proof/paper-index.md) · [Reproduce](proof/README.md) · [中文](README.zh-CN.md)

Which products of consecutive composite integers become products of factorials when raised to a positive integer power? **Exactly three intervals work.** In each of them every positive exponent works, and all the factorizations can be written down.

This repository accompanies a research manuscript and its Lean 4 proof. The manuscript is a preprint in anonymous review format. Its publication status is independent of the formal checks below.

## The classification

Let $W$ be the product of at least two consecutive composite integers. Let $e$ be a positive integer. Factorials have indices at least 2. Order is immaterial and repetitions are allowed.

| Interval | $W$ | All factorizations of $W^e$ | Integer parameter |
| --- | ---: | --- | --- |
| $[8,9]$ | 72 | $(2!)^{e-2j}(3!)^{2e-j}(4!)^j$ | $0\le j\le\lfloor e/2\rfloor$ |
| $[8,10]$ | 720 | $(3!)^{e-j}(5!)^{e-j}(6!)^j$ | $0\le j\le e$ |
| $[15,16]$ | 240 | $(2!)^e(5!)^e$ | Unique |

Theorem 1.1 also characterizes these intervals by a condition on prime valuations. The vector of valuations of $W$ is a finite nonnegative real linear combination of factorial valuation vectors if and only if some positive power of $W$ is a product of factorials.

## Hickerson’s four identities

Consider $n!=a_1!\cdots a_k!$ with $n-1>a_1\ge\cdots\ge a_k\ge2$. Cancelling $a_1!$ leaves at least two consecutive integers, all composite. Taking $e=1$ in the table gives the full list.

$$
\begin{aligned}
9!  &= 7!\,(3!)^2\,2!,\\
10! &= 7!\,6!,\\
10! &= 7!\,5!\,3!,\\
16! &= 14!\,5!\,2!.
\end{aligned}
$$

For $(n!)^e$, require the largest index to be at most $n-2$ and to occur **at least $e$ times**. It then occurs exactly $e$ times. The number of such factorizations over all $n$ is $\lfloor e/2\rfloor+e+3$.

## Inspect the formal statements

The declarations below are in the namespace `Hickerson`. Start with the explicit set equality in `Paper.four`. The formulation uses ordinary lists and factorials, so the four solutions and the exclusion of the trivial case can be read directly.

| Question | Lean declaration |
| --- | --- |
| Which intervals occur? | [`Paper.intervals`](proof/formal/upstream/Hickerson/Audit.lean#L17) |
| What are all the multiplicities? | [`Final.power_iff`](proof/formal/upstream/Hickerson/Final.lean#L60) |
| What are the four solutions? | [`Paper.four`](proof/formal/upstream/Hickerson/Audit.lean#L43) |
| How many factorizations have the required maximum? | [`Paper.count`](proof/formal/upstream/Hickerson/Audit.lean#L49) |
| Where does the height inequality enter? | [`cyclicHeight`](proof/formal/upstream/Hickerson/External.lean#L15) and [`Paper.hexagonal`](proof/formal/upstream/Hickerson/Audit.lean#L56) |

The [section index](proof/paper-index.md) links 47 declarations to the manuscript. The [proof map](proof/proof-map.md) follows the dependency graph. Section 1 of the paper discusses prior results on finiteness, bounded searches, conditional classifications and the two-factor problem.

## How the proof works

1. If $P$ is the largest prime divisor of $W$, the mass of the factorial indices at least $P$ gives $(P!)^{v_P(W)}\mid W$. This divisibility survives the passage to arbitrary powers.
2. A cyclic height inequality applied in both orders to nearby integers, followed by a seven-term majorant for the prime weights, bounds the endpoint by $10^{10000}$. Above 97,527 the analytic length bound is 14.
3. A covering in the valuations at 2 and 3 forces residue conditions. The formal proof checks the covering and the rejection of every matching residue on 2,549 bands. The certificate still covers lengths up to 19, the preliminary bound. The last five lengths need no residue tests.
4. In the small range six intervals survive the weaker test $P!\mid W$. Valuation inequalities eliminate three. The last three yield the table.

The height input is built from [OpenAI’s Lean development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal). The numerical estimate at distances one and two is proved within the project. See Section 2 for the relation to Hotta’s argument.

## Reproduce the checks

Run from the repository root with Python 3.10 or later. The first command checks the tracked manifests, the links into the proof and three small numerical tests. The second also checks the large range and regenerates the lists in memory. These commands use the Python standard library.

```sh
python -B -X utf8 scripts/check.py
python -B -X utf8 scripts/check.py --full
```

For the **Lean proof**, install Git and Lean 4.34.1, including Lake. Follow the [setup instructions](proof/README.md#reproduce-a-check) to set `HICKERSON_LEAN_BIN`. The first command below fetches the pinned Mathlib revision and cache. The second builds the proofs and audits the certificates.

```sh
cd proof
python -B -X utf8 formal/bootstrap.py
python -B -X utf8 -u formal/verify.py --jobs 2
```

The [recorded build](proof/VERIFICATION.txt) covers 122 project modules and 798 upstream modules. The [axiom audit](proof/formal/upstream/Hickerson/Audit.lean#L65) checks the dependencies of 26 declarations against `propext`, `Classical.choice` and `Quot.sound`. A separate [numerical log](proof/logs/crosscheck.txt) records the independent integer checks. The automated repository checks cover integrity and numerical tests. Full Lean verification requires the build above.

## Attribution and reuse

OpenAI Codex contributed to developing the arguments, searching the literature, constructing the computations, implementing the Lean proofs, reviewing the work and drafting the paper. The checks run without a language model. See the paper for the disclosure and references.

The original Lean and Python code is licensed under [Apache-2.0](LICENSE). For the upstream snapshot, paper, documentation and separate data, see [licensing and attribution](LICENSING.md). [Citation metadata](CITATION.cff) describes the software under a collective credit. The manuscript retains its anonymous title page. Please include the commit reviewed when citing the draft.
