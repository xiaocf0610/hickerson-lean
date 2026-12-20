# Hickerson’s conjecture and products of consecutive composite integers

[Paper (PDF)](paper/hickerson.pdf) · [Lean statements](proof/formal/upstream/Hickerson/Audit.lean#L43) · [Paper to Lean](proof/paper-index.md) · [Reproduce](proof/README.md) · [中文](README.zh-CN.md)

Write $n!$ as a product of smaller factorials, each with index between $2$ and $n-2$. **Over all $n$, there are exactly four such factorizations.**

This is Hickerson’s conjecture. We prove it and extend the classification to arbitrary positive powers of products of consecutive composite integers. The full proof is formalized in Lean 4.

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

These four identities have long been known. [Prizmic’s Lean proof of Erdős problem 373](https://github.com/markprizmic1-source/erdos373-lean/tree/95789428061ba23a3fcda5509c0dbede0acbbc17) establishes that the solution set is finite. Even a finite set could contain a fifth solution at some very large $n$.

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

**Theorem 1.1 rules this out.** If a factorization exists for even one positive integer $e$, the interval must be one of the three below. For each of them every positive exponent works. The table gives all possibilities.

| Interval | $W$ | All factorizations of $W^e$ | Integer parameter |
| --- | ---: | --- | --- |
| $[8,9]$ | 72 | $(2!)^{e-2j}(3!)^{2e-j}(4!)^j$ | $0\le j\le\lfloor e/2\rfloor$ |
| $[8,10]$ | 720 | $(3!)^{e-j}(5!)^{e-j}(6!)^j$ | $0\le j\le e$ |
| $[15,16]$ | 240 | $(2!)^e(5!)^e$ | Unique |

At $e=1$ the three rows give one, two and one factorizations, respectively. Multiplying back by $7!$, $7!$ and $14!$ recovers the four identities above. This is Corollary 1.2.

## How can one argument handle every exponent?

Let $P$ be the largest prime factor of $W$, and let $v_P(W)$ be its exponent in $W$. Any factorization of $W^e$ into factorials forces a divisibility condition independent of $e$.

$$
(P!)^{v_P(W)}\mid W.
$$

Every factorial divisible by $P$ in the factorization has index at least $P$ and strictly less than $2P$. Otherwise a prime between $P$ and $2P$, guaranteed by Bertrand’s postulate, would divide $W$, contradicting the maximality of $P$.

Each such factorial is a multiple of $P!$ and contributes exactly one factor of $P$. There must be $e\cdot v_P(W)$ of them, so $(P!)^{e\cdot v_P(W)}\mid W^e$. Comparing prime exponents on both sides lets us cancel $e$.

For instance, $14\cdot15=210$ has largest prime factor $7$. Since $7!$ does not divide $210$, this rules out every positive power of $210$ at once.

Sections 2–4 combine this divisibility with a [cyclic height theorem](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal) to bound the right endpoint by $n\le 10^{10000}$. This range is far too large to search one integer at a time. Section 5 uses the exponents of $2$ and $3$ in $W$ to rule out whole families of intervals by congruences. Section 6 handles the small range and determines every factorization in the table.

## Reading and checking the proof

- **Read the paper.** [Section 1](paper/hickerson.pdf) also gives an equivalent condition on prime valuation vectors. Corollary 1.3 counts factorizations of $(n!)^e$ in which the largest index is at most $n-2$ and occurs at least $e$ times. The [TeX source](paper/hickerson.tex) is included.
- **Inspect the statements.** Start with the four solutions in [`Paper.four`](proof/formal/upstream/Hickerson/Audit.lean#L43), then see [`Paper.intervals`](proof/formal/upstream/Hickerson/Audit.lean#L17) and [`Final.power_iff`](proof/formal/upstream/Hickerson/Final.lean#L60). The [section index](proof/paper-index.md) and [proof map](proof/proof-map.md) trace the intermediate results.
- **Verify the proof.** The [reproduction guide](proof/README.md#reproduce-a-check) explains how to build the full Lean proof and run the independent Python checks separately. To check the paper and proof package against their manifests and repeat the numerical checks, run `python -B -X utf8 scripts/check.py --full` at the repository root with Python 3.10 or later.

**Preprint** · Chufeng Xiao, [*Hickerson’s conjecture and products of consecutive composite integers*](paper/hickerson.pdf).

GPT-6.3 Astra was used extensively through OpenAI Codex to develop the mathematical arguments, formalize the proofs in Lean, and draft and review the manuscript.

When citing the [formalization](CITATION.cff), include the commit you checked. See the [license for the original code](LICENSE) and [terms for other materials](LICENSING.md).
