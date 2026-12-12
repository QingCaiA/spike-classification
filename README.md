# Squares of integer distance graphs with one extra step

[中文结果](RESULTS.zh-CN.md) · [Proof guide](PROOF.md) · [Prior work and limits](PRIORITY.md) · [Types and axioms](verification/statements.txt)

For integers $2\le m<a$, join integers at distances $1,\ldots,m,a$. Write $\chi$ for the chromatic number of the square. Different vertices joined by one edge or a walk of two edges must have different colors. This is the second question in [Benmedjdoub, Sopena and Bouchemakh, §6, p. 12](https://arxiv.org/pdf/1602.09111#page=12).

**The proposed formula fails on exactly one possible residue class.** We prove it on every other residue, including matching bounds for arbitrary multiplicities. We give exact counterexamples, a whole two-parameter region of exact values, and a finite decision procedure for every input. **A uniform closed formula for the remaining residue is open here.** Finite decidability was known for general finite distance sets.

## Where the formula works

Put $L=2m+1$, $K=L+2$ and $n=a+m+1=qK+r$, with $0\le r<K$. The table defines a rational number $F$ and an integer upper bound $U=\lceil F\rceil$.

| Residue | $F$ | Ordinary chromatic number |
|---|---|---|
| $0,K-1$ | $K$ | $K$ |
| $1\le r\le K-5$ | $n/q$ | $U$ |
| $K-4=L-2$ | $n/q$ | $U$ is an upper bound and can be arbitrarily far above the answer |
| $K-3=L-1$ | $(2n-L)/(2q)$ | $U$ |
| $K-2=L$ | $(3n-2L-1)/(3q)$ | $U$ |

The first row handles $q=0$. Outside $r=K-4$, assigning $b$ distinct labels per vertex with disjoint sets on square edges is possible with $k$ labels **if and only if** $bF\le k$. See [Formula](Solution/Formula.lean), in particular `square_multi_except`, `square_upper` and `square_except`. The lower bounds include nonperiodic colorings of the entire integer line.

The ordinary equality $\chi=U$ also holds under any one of the following conditions.

* $2\le m\le5$ for every $a>m$ ([small](Solution/Results.lean)).
* $q\le2$ ([early](Solution/First.lean)) or $q\ge L-2$ ([square_except](Solution/Formula.lean)).
* $4q(U-1)<4n-L$ ([rounded](Solution/Border.lean)).

In particular if $n>(L-2)K-4$, only $K$ on the first row and $K+1$ elsewhere occur. The endpoint needs $K+2$ for $m=3,4,5$. We do not settle endpoint optimality for all $m$. See [Tail](Solution/Tail.lean) and [critical_small](Solution/Results.lean).

## Why the exceptional residue is different

| $m$ | $a$ | $q$ | $U$ | Exact $\chi$ |
|---|---|---|---|---|
| 24 | 175 | 3 | 67 | 66 |
| 15 | 145 | 4 | 41 | 40 |
| $70s+15$ | $630s+145$ | 4 | $175s+41$ | $172s+40$ for every integer $s\ge0$ |

The second example is the first member of the progression. Quotient three is the **first quotient** where failure is possible. This is a statement about the quotient, with no claim of minimal $m$ or $a$. For **every fixed** $q\ge3$ and every integer $b\ge0$ we give valid inputs with that quotient and $\chi+b<U$. See [Results](Solution/Results.lean), [First](Solution/First.lean) and [fixed_quotient_gap](Solution/Cover.lean).

For $r=L-2$ and $q\ge2$, put
$$A=2n-L,\quad B=3n-2L-1,\quad P=(3q-1)A-B-1,\quad N=(3q-2)(2q-1).$$
Our general bounds include
$$\left\lceil\frac{4n-L}{4q}\right\rceil\le\chi\le
\min\left(U,\,2\left\lceil\frac{P}{2N}\right\rceil+2\right).$$
The independent rectangle $Ai+Bj\bmod P$, $0\le i<3q-2$, $0\le j<2q-1$, also gives an $N$-fold coloring with $P$ labels. At $n=(L-2)K-4$ its density exceeds $1/(K+1)$ precisely for $m\ge6$. Thus an upper bound of $1/(K+1)$ on the density of every independent set cannot prove the proposed endpoint lower bound there. This leaves the ordinary coloring question open. See [General](Solution/General.lean), [Comparison](Solution/Comparison.lean), [Cover](Solution/Cover.lean) and [Border](Solution/Border.lean).

## What is fully classified

[`Spike.answer_exact`](Solution.lean) proves `SquareExact m a (answer m a)` for every valid input. The result contains a coloring and a lower bound against every smaller palette. The difficult residual cases use a potentially enormous finite search. [Finite](Solution/Finite.lean) proves the period criterion and completeness of the search. This provides an exact algorithm, with no assertion that it is practical on all inputs or that it resolves the open problem in closed form.

The [63 entries](Solution/Table.lean) missing from the [earlier classifier](https://github.com/QingCaiA/interval-spike-squares/tree/21b14ea1ce39cfebfb960d97af740a47cae97c4a) are covered without that search. `gaps_iff` and `gap_unique` check the list, and `all_gaps` proves all entries. There are 10, 20 and 33 for $m=3,4,5$ respectively. In particular $\chi(3,28)=11$. The 63 count gaps in the earlier program. Some answers are consequences of earlier literature.

## Reproduce

Lean 4.36.0, bundled Lake and Std, no external Lean packages. Run in a fresh checkout with Python 3.10 or later.

```sh
python verify.py
```

The optional `python verify.py --regenerate --record` also uses Node.js (tested with 26.14.0) to recreate the 23 certificate files in the scratch checkout and checks byte equality. It writes fresh verification logs. The JavaScript generator has no role in the proof import graph. Its proposed paths are checked by Lean with `decide +kernel`.

[Build](verification/build.txt) · [Generation](verification/generation.txt) · [Full declaration audit](verification/axioms.txt) · [Fresh kernel replay](verification/replay.txt) · [SHA-256](verification/sha256.txt) · [Legacy comparison](verification/legacy.txt)

```lean
import Solution
#eval Spike.answer 3 28
#eval Spike.answer 5 107
#eval Spike.answer 24 175
#eval Spike.answer 85 775
#print axioms Spike.progression
```

This AI-assisted research note has not been peer reviewed. Formal verification checks the stated mathematics. It cannot determine worldwide priority.
