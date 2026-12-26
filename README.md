# A proof and generalization of Hickerson’s conjecture on products of factorials

**Chufeng Xiao** · [Preprint and Lean proof first released 20 December 2026](https://github.com/xiaocf0610/hickerson-lean/releases/tag/v1.0.0) · [中文](README.zh-CN.md)

[Revised paper (PDF)](paper/revised/hickerson.pdf) · [Original paper (PDF)](paper/hickerson.pdf) · [Palomar verification](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1) · [Lean proofs](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean) · [Zenodo archive](https://doi.org/10.5281/zenodo.25453933) · [How to cite](#how-to-cite)

**We prove Hickerson’s conjecture unconditionally.** Up to permutation, $n!=a_1!\cdots a_k!$ with $k\ge1$ and $2\le a_i\le n-2$ has exactly four solutions. One occurs at $n=9$, two at $n=10$ and one at $n=16$. The identities were known. We prove that the list is complete for arbitrary $n$ and $k$.

**A stronger theorem classifies powers of interval products.** Take at least two consecutive integers, all composite, and let $W$ be their product. Some positive integer power of $W$ is a product of factorials $u!$ with $u\ge2$ if and only if the interval is $[8,9]$, $[8,10]$ or $[15,16]$. We determine every factorization for every positive exponent. For $(n!)^e$ we also [count the factorizations](#counting-factorizations-of-a-factorial-power) in which $2\le a_i\le n-2$ and the largest index occurs at least $e$ times.

The proof is formalized in Lean 4. [Palomar verified nine statements](proof/README.md#palomar-verification) covering the classification and its consequences.

## Which factorials are products of smaller factorials?

We allow repeated factors and ignore their order. Two of the four factorizations occur at $n=10$.

$$
10! = 7!\cdot 6! = 7!\cdot 5!\cdot 3!.
$$

Why exclude $(n-1)!$? Allowing it gives an infinite family immediately. For every integer $r\ge 3$, setting $n=r!$ gives $n!=(n-1)!\cdot r!$.

With this restriction, Erdős asked whether there are only finitely many solutions as $n$ varies. [Hickerson conjectured](https://old.renyi.hu/~p_erdos/1976-39.pdf#page=4) that the only solutions besides the two for $10!$ are

$$
9! = 7!\cdot (3!)^2\cdot 2!, \qquad 16! = 14!\cdot 5!\cdot 2!.
$$

[Prizmic’s Lean proof of Erdős problem 373](https://github.com/markprizmic1-source/erdos373-lean/tree/95789428061ba23a3fcda5509c0dbede0acbbc17) establishes finiteness. Finiteness alone leaves open the possibility of a fifth solution at some very large $n$.

For exactly two factors on the right, [a proof of Surányi’s conjecture](https://github.com/Siddhartha-Mahajan/suranyi-lean/tree/4bed305bd6c6483ccb9302893305b21e50e759c0) gives $10!=7!\cdot 6!$ as the unique solution. For an arbitrary number of factors, [Nair and Shorey](https://hrj.episciences.org/5117/pdf#page=4) confirmed the list for $n\le\exp(80)$ and, assuming Baker’s explicit $abc$ conjecture, for all $n$. **We rule out every other solution without that assumption.**

## Why do four identities come from three intervals?

Cancel $7!$ in both factorizations of $10!$ to get

$$
8\cdot9\cdot10 = 720 = 6! = 5!\cdot 3!.
$$

Both solutions come from $[8,10]$. The same cancellation for $9!$ and $16!$ leaves $8\cdot9$ and $15\cdot16$, respectively.

In general, let $b!$ be the largest factorial on the right. Cancelling it leaves $(b+1)(b+2)\cdots n$ on the left, with at least two terms. Any prime in this interval would exceed $b$, so it could divide none of the remaining factorials. Thus every integer in the interval is composite.

## What changes when we take powers?

Let $W$ be the product of two or more consecutive integers, all composite. For a positive integer $e$, we ask when $W^e$ is a product of factorials with indices at least $2$.

Taking powers can give new factorizations. For example, $72=8\cdot9$ factors only as $2!\cdot (3!)^2$. Squaring this gives one factorization of $72^2$. Another is $4!\cdot (3!)^3$.

Could a positive power of $W$ admit a factorization even if $W$ itself has none?

**Taking powers never adds an interval.** [Theorem 1.1 and Table 1](paper/revised/hickerson.tex#L122-L147) show that if even one positive exponent works, the interval must be one of the three below. Every positive exponent works on each of them.

| Interval | $W$ | All factorizations of $W^e$ | Integer parameter | Count |
| --- | ---: | --- | --- | ---: |
| $[8,9]$ | 72 | $(2!)^{e-2j}(3!)^{2e-j}(4!)^j$ | $0\le j\le\lfloor e/2\rfloor$ | $\lfloor e/2\rfloor+1$ |
| $[8,10]$ | 720 | $(3!)^{e-j}(5!)^{e-j}(6!)^j$ | $0\le j\le e$ | $e+1$ |
| $[15,16]$ | 240 | $(2!)^e(5!)^e$ | Unique | $1$ |

At $e=1$ the three rows give one, two and one factorizations, respectively. Multiplying back by $7!$, $7!$ and $14!$ recovers the four identities in [Corollary 1.2](paper/revised/hickerson.tex#L160-L169).

The same classification holds if we relax the problem to real coefficients. The prime exponent vector of $W$ is a finite nonnegative real linear combination of the vectors of factorials $u!$ with $u\ge2$ exactly for these three intervals.

## Counting factorizations of a factorial power

Fix $e\ge1$ and write $(n!)^e$ as a product of factorials with indices in $[2,n-2]$. Suppose **the largest index $b$ occurs at least $e$ times**. Cancelling $(b!)^e$ leaves $W^e$ for the interval $[b+1,n]$. In each row of the table every remaining index is smaller than $b$.

Thus $b$ occurs exactly $e$ times, and the possible pairs $(n,b)$ are precisely $(9,7)$, $(10,7)$ and $(16,14)$. Adding the row counts gives [Corollary 1.3](paper/revised/hickerson.tex#L174-L191). Across all $n$, the number of such factorizations up to permutation is

$$
(\lfloor e/2\rfloor+1)+(e+1)+1=\lfloor e/2\rfloor+e+3.
$$

For $e=2$ this gives six factorizations. One of them, $(9!)^2=(7!)^2\cdot 4!\cdot (3!)^3$, cannot be obtained by squaring any of the four original factorizations.

## How can one argument handle every exponent?

Let $P$ be the largest prime factor of $W$, and let $v_P(W)$ be its exponent in $W$. Any factorization of $W^e$ into factorials forces a divisibility condition independent of $e$.

$$
(P!)^{v_P(W)}\mid W.
$$

Every factorial divisible by $P$ in the factorization has index at least $P$ and strictly less than $2P$. Otherwise a prime between $P$ and $2P$, guaranteed by Bertrand’s postulate, would divide $W$, contradicting the maximality of $P$.

Each such factorial is a multiple of $P!$ and contributes exactly one factor of $P$. There must be $e\cdot v_P(W)$ of them, so $(P!)^{e\cdot v_P(W)}\mid W^e$. Comparing prime exponents on both sides lets us cancel $e$.

The exponent on $P!$ matters. Take $W=24\cdot25=600$. Here $5!$ divides $600$, but $v_5(600)=2$ and $(5!)^2$ does not divide $600$. This excludes every positive power of $600$ at once.

In Sections 2–4 we combine this divisibility with [OpenAI’s cyclic height theorem](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal) to bound the right endpoint by $n\le 10^{10000}$. How can we exclude all but three intervals in a range this large?

- For $97528\le n\le 10^{10000}$, we use the exponents of $2$ and $3$ in $W$ to rule out whole families of intervals by congruences. Our [certificate](paper/revised/hickerson.tex#L1418-L1436) groups the possibilities into 2,549 bands. [Lean checks](proof/README.md#what-the-build-verifies) both coverage and exclusion.
- For $n\le 97527$, just [six intervals](paper/revised/hickerson.tex#L1441-L1498) pass the weaker test $P!\mid W$. [Inequalities between prime exponents](paper/revised/hickerson.tex#L1509-L1521) eliminate three of them, including $[24,25]$. For the remaining three we solve for the multiplicities of the factorials and obtain the table above.

## Reading and checking the proof

- **Read the paper.** The [revised preprint](paper/revised/hickerson.pdf) and its [TeX source](paper/revised/hickerson.tex) use the same numbers for Theorem 1.1, Table 1 and Corollaries 1.2 and 1.3 as the [original preprint](paper/hickerson.pdf). The [index of 47 Lean declarations](proof/paper-index.md) follows the original numbering. Section 7 of the revision explains how the two versions correspond. The [proof map](proof/proof-map.md) shows the dependencies.
- **Inspect the verified statements.** [Palomar v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1) covers [nine statements](proof/README.md#palomar-verification), including the [interval classification](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L10-L21), the [complete list](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L38-L42) and the [maximum $n=16$](https://github.com/xiaocf0610/hickerson-lean/blob/d37238ba0ed0a95c1abd5b8a01bedc886091d2af/Solution.lean#L70-L74).
- **Reproduce the checks.** The [guide](proof/README.md#reproduce-a-check) explains how to build the original Lean proof and run the independent Python checks separately. To check the manifests and repeat the numerical work, run `python -B -X utf8 scripts/check.py --full` at the repository root with Python 3.10 or later.

## Related work

Rahil Banthia [reports](https://github.com/anotb/power-factorials/blob/1b606baed5955b9d5745c8fdf4b71773db655d6c/README.md#L68-L72) that he began his independent proof of the four-solution classification after Xiao’s 20 December release. He credits the comparison with Xiao’s results for motivating his [work on arbitrary powers](https://github.com/anotb/power-factorials/blob/1b606baed5955b9d5745c8fdf4b71773db655d6c/paper/powers.tex#L36-L59). Citing Theorem 1.1 and Corollary 1.3, he proves that even without the multiplicity condition, only finitely many $n$ can occur as $e$ varies. The exact count in Corollary 1.3 uses that condition.

## How to cite

The two preprints are versions of the same work. Cite the version you used. The Palomar record covers the Lean statements listed in the verification guide.

- **Revised preprint.** Chufeng Xiao, [*A proof and generalization of Hickerson’s conjecture on products of factorials*](paper/revised/hickerson.pdf), 2026. The revision expands the exposition and retains the original classification. Please include the commit you consulted.
- **Original preprint.** Chufeng Xiao, [*Hickerson’s conjecture and products of consecutive composite integers*](https://github.com/xiaocf0610/hickerson-lean/blob/a9c206a974697f5e3aa4887ba75e8eedebfbb32a/paper/hickerson.pdf), 20 December 2026.
- **Original software.** Chufeng Xiao, *hickerson-lean — a Lean 4 formalization of Hickerson’s conjecture*, v1.0.0, Zenodo, 2026. DOI [10.5281/zenodo.25453933](https://doi.org/10.5281/zenodo.25453933). The [project DOI](https://doi.org/10.5281/zenodo.25453932) covers all software releases. For other revisions include the commit used. See [CITATION.cff](CITATION.cff).
- **Verified formalization.** Chufeng Xiao, *A proof and generalization of Hickerson’s conjecture on products of factorials*, [PALOMAR-2026-12-24-000190, v1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000190&version=1), 24 December 2026, commit [`d37238ba`](https://github.com/xiaocf0610/hickerson-lean/tree/d37238ba0ed0a95c1abd5b8a01bedc886091d2af).

## Acknowledgments and licensing

GPT-6.3 Astra was used extensively through OpenAI Codex to develop the mathematical arguments, formalize the proofs in Lean, and draft and review the manuscript.

See the [license for the original code](LICENSE) and [terms for other materials](LICENSING.md).
