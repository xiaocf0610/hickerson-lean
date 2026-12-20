# From the manuscript to the source

*Hickerson’s conjecture and products of consecutive composite integers*

The references below use the section and result numbers in the accompanying manuscript. Each link names the file and the first line of the declaration in this release. Open the indicated line manually if your reader ignores line links. Prefix all declaration names with `Hickerson.`. The index covers the logical results, including intermediate estimates used in the exposition. It also identifies a few auxiliary results that can be read independently of the main proof.

For a first reading, check the statements of `Paper.intervals`, `Paper.four` and `Paper.count`, then `Final.power_iff`. The first three use standard Lean and Mathlib notions. The last one uses the local table predicate and equivalence up to permutation.

| Location | Declaration | File and line | What to compare |
| --- | --- | --- | --- |
| 1 / Theorem 1.1 | `Paper.intervals` | [Audit.lean L17](formal/upstream/Hickerson/Audit.lean#L17) | The three conditions, the factorial quotient and existence for every positive exponent. |
| 1 / Theorem 1.1 | `Final.main` | [Final.lean L53](formal/upstream/Hickerson/Final.lean#L53) | Assembles the classification and the table. No height assumption remains. |
| 1 / Equation (1.1) | `cone_to_power` | [Cone.lean L101](formal/Hickerson/Cone.lean#L101) | A finite set of real coefficients gives a common positive integer exponent. |
| 1 / Equation (1.1) | `cone_iff_power` | [Reduction.lean L60](formal/Hickerson/Reduction.lean#L60) | Both implications for an arbitrary composite interval. |
| 1 / Table 1 | `Final.power_iff` | [Final.lean L60](formal/upstream/Hickerson/Final.lean#L60) | All multiplicities for a fixed positive exponent up to permutation. |
| 1 / Corollary 1.2 | `Paper.four` | [Audit.lean L43](formal/upstream/Hickerson/Audit.lean#L43) | Exact equality of sets of sorted lists, with repetitions allowed. |
| 1 / Corollary 1.2 | `Final.erdos_373` | [Final.lean L71](formal/upstream/Hickerson/Final.lean#L71) | Finiteness of the set now listed explicitly. |
| 1 / Corollary 1.2 | `Final.maximal_solution` | [Final.lean L74](formal/upstream/Hickerson/Final.lean#L74) | The largest endpoint is 16. |
| 1 / Corollary 1.2 | `Final.suranyi` | [Final.lean L78](formal/upstream/Hickerson/Final.lean#L78) | The only nontrivial two-factor identity. |
| 1 / Corollary 1.3 | `Final.powers` | [Final.lean L84](formal/upstream/Hickerson/Final.lean#L84) | The three sorted families after restoring the largest index. |
| 1 / Corollary 1.3 | `Final.repeated_pairs` | [Final.lean L91](formal/upstream/Hickerson/Final.lean#L91) | The exact possible pairs of endpoint and maximum index. |
| 1 / Corollary 1.3 | `Final.repeated` | [Final.lean L96](formal/upstream/Hickerson/Final.lean#L96) | The largest index occurs exactly e times. |
| 1 / Corollary 1.3 | `Paper.count` | [Audit.lean L49](formal/upstream/Hickerson/Audit.lean#L49) | Cardinality over all endpoints, with the prescribed maximum and multiplicity. |
| 2 / Proposition 2.1 | `Final.pair` | [Final.lean L21](formal/upstream/Hickerson/Final.lean#L21) | Coefficient 0.069 and additive 6 at both distances. |
| 2 / Theorem 2.2 | `cyclicHeight` | [External.lean L15](formal/upstream/Hickerson/External.lean#L15) | Construction from the upstream spectral and local estimates. |
| 2 / Theorem 2.2 | `Point.hexagonal_of_global` | [Hexagonal.lean L153](formal/upstream/Hickerson/Hexagonal.lean#L153) | General specialization for arbitrary q greater than 1. |
| 2 / Theorem 2.2 | `Paper.hexagonal` | [Audit.lean L56](formal/upstream/Hickerson/Audit.lean#L56) | Unconditional form of the single-point statement. |
| 2 / Equation (2.6) | `Point.activeJet` | [PointGlobal.lean L48](formal/upstream/Hickerson/PointGlobal.lean#L48) | Jet bounds for primes dividing the product. |
| 2 / Table 2 and (2.8) | `Gain.ordinary_average` | [GainAverage.lean L76](formal/Hickerson/GainAverage.lean#L76) | Average for the two orders away from 3, including the tail. |
| 2 / Exceptional prime | `Gain.three_average` | [GainAverage.lean L88](formal/Hickerson/GainAverage.lean#L88) | Loss at the prime 3. |
| 2 / Proposition 2.1 | `Point.pairEstimate` | [PointGlobal.lean L135](formal/upstream/Hickerson/PointGlobal.lean#L135) | The actual application to the algebraic point, conditional here on the cyclic inequality supplied in External. |
| 3 / Lemma 3.1 | `real_window` | [RealWindow.lean L65](formal/Hickerson/RealWindow.lean#L65) | Mass and divisibility for the original real coefficients. The local step hgap proves r less than n−d. The conjunction exports r less than n−d+1. |
| 3 / Lemma 3.2 | `interval_bound` | [Interval.lean L138](formal/Hickerson/Interval.lean#L138) | Sum over edges and repeated prime costs. |
| 3 / Lemma 3.3 | `slot` | [WindowSlot.lean L44](formal/Hickerson/WindowSlot.lean#L44) | Concentration at one entry up to the valuation of (d−1)!. |
| 3 / Lemma 3.3 | `residue` | [WindowSlot.lean L75](formal/Hickerson/WindowSlot.lean#L75) | Passage to a residue less than the length. |
| 3 / Equation (3.5) | `binary_factorial` | [WindowBinary.lean L28](formal/Hickerson/WindowBinary.lean#L28) | Elementary halving estimate for a single factorial. |
| 3 / Lemma 3.4 | `length_lt` | [Length.lean L127](formal/Hickerson/Length.lean#L127) | The coarse bound d less than three times the binary ceiling. |
| 4 / Lemma 4.1 | `Weights.factorial_majorant` | [WeightsFloor.lean L78](formal/Hickerson/WeightsFloor.lean#L78) | Seven factorials obtained from the floor majorant. |
| 4 / Lemma 4.1 | `Weights.tail` | [WeightsTail.lean L55](formal/Hickerson/WeightsTail.lean#L55) | The analytic range starting at 40000. |
| 4 / Lemma 4.1 | `Weights.finiteSmall` | [WeightsBlocks.lean L26](formal/Hickerson/WeightsBlocks.lean#L26) | First 27 integer blocks, through 8000. |
| 4 / Lemma 4.1 | `Weights.finiteLarge` | [WeightsBlocks.lean L31](formal/Hickerson/WeightsBlocks.lean#L31) | Next 27 blocks, through 39999. |
| 4 / Lemma 4.1 | `weights_small` | [Weights.lean L14](formal/Hickerson/Weights.lean#L14) | Bound 4340 and the sharper bound for length two. |
| 4 / Lemma 4.1 | `weights_large` | [Weights.lean L18](formal/Hickerson/Weights.lean#L18) | Coefficient 0.0676 above 8000. |
| 4 / Proposition 4.2 | `Final.cutoff` | [Final.lean L29](formal/upstream/Hickerson/Final.lean#L29) | Endpoint bound and length at most 14 above 97527 under the cone hypothesis. |
| 4 / Table 3 | `length_sharp` | [CutoffStrong.lean L124](formal/Hickerson/CutoffStrong.lean#L124) | Piecewise length bounds for a positive power. |
| 5 / Lemma 5.1 | `Planes.reverse_bound` | [PlanesMath.lean L103](formal/Hickerson/PlanesMath.lean#L103) | Reversed implication for one prime and one admissible plane. |
| 5 / Lemma 5.2 | `Sweep.slices` | [Slices.lean L50](formal/Hickerson/Slices.lean#L50) | Right endpoint principle. The band checker verifies individual rectangles directly. |
| 5 / Equation (5.10) | `Residue.Pass.reject` | [Residue.lean L244](formal/Hickerson/Residue.lean#L244) | Every matching representative is excluded via a checked divisor. |
| 5 / Computation 5.3 | `clear_band` | [Band.lean L16](formal/Hickerson/Band.lean#L16) | Combine coverage and rejection with identical parameters. |
| 5 / Computation 5.3 | `Cleared.link` | [Band.lean L36](formal/Hickerson/Band.lean#L36) | The band endpoints join without a gap. |
| 5 / Table 4 | `Bands.large` | [Large.lean L6077](formal/Hickerson/Large.lean#L6077) | Exclusion for lengths 2 through 19. The independent counts are in the Python logs. |
| 5 / Computation 5.3 | `Final.exclusion_cone` | [Final.lean L42](formal/upstream/Hickerson/Final.lean#L42) | Exclusion for the real coefficient formulation. |
| 6 / Computation 6.1 | `small_iff` | [SmallIff.lean L28](formal/Hickerson/SmallIff.lean#L28) | Both directions of the six-row test in Table 5. |
| 6 / Table 5 | `terminal_iff` | [Terminal.lean L157](formal/Hickerson/Terminal.lean#L157) | Factorial multiplicities for all six candidates and all positive exponents. |
| 6 / Theorem 1.1 | `terminal_perm_iff` | [ConclusionTable.lean L65](formal/Hickerson/ConclusionTable.lean#L65) | Translate counts into the list formulation. |
| 6 / Theorem 1.1 | `Final.classification` | [Final.lean L49](formal/upstream/Hickerson/Final.lean#L49) | Join the small and large ranges. |
| 7 / Formal statements | `Final.exclusion` | [Final.lean L38](formal/upstream/Hickerson/Final.lean#L38) | The integer-power exclusion can also be inspected independently of the cone formulation. |

## Reading the two arguments together

The representation problem in Section 1 starts with arbitrary real coefficients. Section 3 keeps the original coefficients for the mass identity. In the main Lean route, clearing denominators once allows the subsequent inequalities to be raised to an arbitrary positive integer power. This explains the presence of `Represents` even in intermediate results used for the real formulation. Every exponent is quantified. The variable is never capped.

The general specialization in Section 2 and the application to the algebraic point both use the same verified cyclic input. The application proves the local and global conditions for that point directly. Hotta's numerical proposition is cited for the idea and for comparison. Its conclusion is not a premise in Lean.

The 14 in Proposition 4.2 is an analytic bound before the exclusion. For the exclusion itself the checked certificate covers the preliminary range through 19. The argument would remain valid with just that preliminary estimate. The final five lengths contribute no residue lists.

The human-readable proof in Section 6 solves small linear systems for the nonnegative coefficients and then clears the parameter. The formal proof gives the exact list classification for every integer exponent by counting each possible index. The continuous parameter description is an explicit calculation in the text. It is not a separate theorem exported by the audit.

The [axiom audit in Audit.lean](formal/upstream/Hickerson/Audit.lean#L65) uses the Lean environment to inspect the transitive dependencies of 26 declarations. Its allowlist consists of `propext`, `Classical.choice` and `Quot.sound`.

For the computation in Section 5, the coefficients chosen in the published search program can be checked by exact integer upper bounds. Lean checks sufficient inequalities and covers rectangles. It does not rely on the search finding an optimal choice. The algebraic test for a rejected residue and the independent Python cofactor test use different witnesses.

See [proof-map.md](proof-map.md) for the dependency structure and regeneration commands, [README.md](README.md) for the build, and [VERIFICATION.txt](VERIFICATION.txt) for the recorded run.
