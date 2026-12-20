# From the paper to the Lean theorems

Use [paper-index.md](paper-index.md) for links in paper order. The six parts below follow the dependency structure of the formalization.

All names below are relative to `Hickerson`. The main entry files are
`formal/upstream/Hickerson/Final.lean` and `formal/upstream/Hickerson/Audit.lean`.
The former combines the analytic and computational arguments. The latter
provides statements with the definitions unfolded and checks an allowlist
of axioms. Files mentioned by their short names are under `formal/Hickerson/`
or `formal/upstream/Hickerson/`.

## 1. Statements and terminal multiplicities

`Defs` uses `n.descFactorial d` for W. Under the interval conditions
`Nat.descFactorial_eq_div` gives n!/(n−d)!. The condition d < n excludes 1
from the interval, so the non-primality test applies only to integers at
least 2. `Represents` includes a strictly positive exponent and lower bound
2 on all indices.

`Hickerson.terminal_iff` in `Terminal.lean` compares the prime exponents of the six
possible products. `ConclusionTable` turns the exponents into lists.
`Final.power_iff` classifies arbitrary lists up to permutation for arbitrary
positive exponents. The three rows of `table` use the following counts.

| W | 2! | 3! | 4! | 5! | 6! | Parameter |
| --- | --- | --- | --- | --- | --- | --- |
| 72 | e − 2j | 2e − j | j | 0 | 0 | 0 ≤ j ≤ ⌊e/2⌋ |
| 720 | 0 | e − j | 0 | e − j | j | 0 ≤ j ≤ e |
| 240 | e | 0 | 0 | e | 0 | Unique |

## 2. Real coefficients and interval structure

`Cone` and `ValVector` prove `cone_iff_power`. For the difficult implication,
a rational linear functional on the reals preserves strict positivity on
the given finite set of positive coefficients and on 1. Scaling clears all
denominators simultaneously. Applying the functional to each valuation
identity gives an integer system with one common exponent. Unique
factorization recovers a product of factorials.

Independently, `real_window` in `RealWindow` proves Lemma 3.1 and its
mass identity for the original coefficients and the actual maximum of
their positive support. It also gives $(P!)^{v_P(W)} \mid W$.
`Window`, `WindowSlot` and `WindowBinary` furnish the integer-power versions
used by the main proof, the prime-slot bound of Lemma 3.3 and the binary
estimate. The exponent is never bounded.

## 3. The height input and the weighted pair estimate

`External` proves `cyclicHeight` by the term
`global_of_spectral @Spectral.inequality localBridge`, with the same three
prerequisite modules as the corresponding step in the upstream Beal proof.
`Hexagonal` proves the single-point specialization in Theorem 2.2 for
arbitrary q > 1. Its admissibility condition is equivalent to the
upstream local condition. The valuation lower bound follows from
integrality. `Paper.hexagonal` discharges the global height input.

`PointAlgebra`, `PointJets`, `PointNorm` and `PointLocal` construct the
quadratic point, check the complex embeddings and prove the local bounds
for all relevant embeddings and jets. `Point` and `PointGlobal` instantiate
the upstream theorem at the point. `GainLocal`, `GainAverage` and `Gain`
use q = 13/4, treat 2 and 3 separately, and combine both orders of the
pair. The exported `Final.pair` is Proposition 2.1 with 0.069 and 6 for
both distances. The argument does not assume a numerical estimate from
an external text.

## 4. Endpoint and length bounds

`IntervalWeights` and `Interval` give Lemma 3.2. `Length` proves the coarse
bound on d. `Weights` proves Lemma 4.1 with the stated constants using the
seven-term estimate of Section 4. On the finite range below 40000 the
proof checks 54 blocks via bounds on products, with 200 verified cached
segments. In the tail, for every integer k ≥ 0, the sum of cᵢ⌊k/i⌋ for
i = 1,…,7 majorizes 1000 Eₖ, with coefficients

```text
736, −1000, −668, 52, −164, 334, −328.
```

Summation over prime powers and Legendre's formula bound 1000 F(m) by
the corresponding linear combination of log(⌊m/i⌋!). Elementary
two-sided logarithm bounds finish the tail. This avoids a large finite table of primes.

`CutoffBits`, `Cutoff` and `Hickerson.cut` in `Reduction`
give n ≤ 10^10000 and d ≤ 19 above 97527. `CutoffDecay` and `CutoffStrong`
sharpen the second bound to d ≤ 14 before the large exclusion. This
sharper conclusion is recorded in `Final.cutoff`. The computation still
checks the full domain with d through 19.

## 5. The two sides of every large band

The data cover the closed interval from 97528 to 10^10000 for each
length 2,…,19. `BandCover` and `BandReject` have the same parameters
d, L, H, M and the same ordered list of jobs.

- `PlanesMath`, `PlanesTable`, `PlanesSweep` and the generated
  `Planes` files prove coverage. Each row encloses a factorial between
  dyadic bounds. The proof checks prime bounds, coefficient bounds and
  rectangle coverage, using 10,891 slices and 31,914 rectangles.
  `Planes.reverse_bound` is the reversed inequality of Lemma 5.1.
  `Sweep.slices` proves the right-endpoint criterion of Lemma 5.2
  separately. The operational checker proves coverage on each rectangle.
- `ResidueCore`, `Residue` and the `ResidueData` files verify the Chinese
  remainder coefficients, generation of the two half sums, ordering and
  closed-interval matching. Every match must have a checked divisor of
  W greater than 1 and coprime to M!. The three dense bands numbered
  213, 216 and 217, with numbering starting from zero, are split into
  sixteen closed subintervals each. `ResidueSplit` proves the implication
  for the whole band.
- `clear_band` combines the two conclusions by definitional equality
  of every parameter, including the job list. `Cleared.link` proves
  adjacency. `Large` uses these lemmas on all 2,549 bands. The endpoints
  of each full length are checked in Lean. `Final.exclusion_cone` states
  the resulting exclusion for real coefficients.

The verification script also runs `PlanesAudit`, which compares the types
of all 2,549 coverage theorems and all 17,819 jobs with the original JSON data.
The residue audit counts 11,627,502 half sums and checks the individual
axiom reports. The JSON reader is outside the main proof dependency graph.

## 6. Small range, assembly and corollaries

`Small` and `SmallIff` prove that on n ≤ 97527 the composite interval
and P! ∣ W filter is equivalent to membership in exactly six cases.
`WindowEnd` and `Terminal` eliminate the three extra cases (25,2),
(81,2) and (225,2). `Final.classification` combines both ranges.
`Final.main`, `Paper.intervals`, `Paper.four` and `Paper.count` close the
theorem and its corollaries. `Conclusions` proves the injectivity of the
enumeration, hence the exact count without double counting.

## Regenerating the finite hints

In a repository checkout, run `cd proof` first. For the standalone supplement,
use the directory containing `formal/` and `crosscheck.py`. The following
checks leave the data unchanged.

```text
python -B -X utf8 formal/assemble.py --check
python -B -X utf8 formal/planes/generate.py --check
python -B -X utf8 formal/residue/generate.py --check
python -B -X utf8 formal/residue/audit.py
```

The last command requires the compiled files and logs. To experiment with
regeneration, use a separate copy. The following commands rewrite the
corresponding generated Lean sources.

```text
python -B -X utf8 formal/planes/generate.py
python -B -X utf8 formal/residue/generate.py --slices --bridge
python -B -X utf8 formal/assemble.py
```

The optional scripts under `formal/weights/` describe the cached products
and choice of blocks. All mathematical conclusions follow from the checked
Lean files. The scripts that found the certificates and the paper's exploratory
cross-checks are outside the logical argument.
