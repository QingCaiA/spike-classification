# Proof guide and statement map

All results use the namespace `Spike`. The [full signatures](verification/statements.txt) specify the parameters, including for auxiliary lemmas. Throughout, $2\le m<a$, $L=2m+1$, $K=L+2$ and $n=a+m+1=qK+r$.

## Scope and dependencies

* [Graph](Spike/Graph.lean) defines the original adjacency on $\mathbb Z$, the square via walks, and `SquareExact`. Its `square_adj_iff` gives precisely $[1,L-1]\cup[n-L,n-1]\cup\{2n-L-1\}$ as forbidden positive differences. [SquareFold](Spike/SquareFold.lean) supplies the corresponding multiple-color version. A $b$-fold assignment gives each vertex $b$ distinct labels, with all cross-pairs distinct on a square edge.
* The eleven files under `Spike/` are [unchanged earlier sources](verification/legacy.txt). The earlier classifier and its table are outside the main proof graph. All new proof modules are under `Solution/` and in [Solution.lean](Solution.lean).
* The earlier `cycle_upper` and `scale_upper` give the period-$n$ construction for $q>0$. `residue_upper`, `clique_bound` and `necessary` handle the minimum palette. The earlier `double_lower` covers $q=2,r=L-2$. [First](Solution/First.lean) uses it in proving the first possible failing quotient.

## Counting on the whole line

[Density](Solution/Density.lean), `density_transfer`, reduces a lower bound $Pb\le kQ$ to $PN\le QT$ for every increasing periodic independent sequence $x_{i+N}=x_i+T$, indexed by all integers. For each label take its occurrences in the first $M$ positions and repeat that finite list with period $M+2n$. The padding excludes all cross-boundary conflicts. Empty columns contribute zero. Summing the bounds over the $k$ columns gives $PMb\le kQ(M+2n)$. Taking $M=2nkQ+1$ rules out $Pb\ge kQ+1$. No periodicity of the initial coloring is imposed.

[Peak](Solution/Peak.lean), `peak`, uses the same reduction. If a palette of at most $h$ works, for each $M$ there must exist $M+1$ increasing independent positions beginning at 0 with $x_i\le hi$. Otherwise the periodic sequence inequality with $(P,Q)=(hM+1,M)$ follows by maximizing $Nx_i-iT$ over one index period. A start at that maximum gives $N(x_{a+i}-x_a)\le iT$. If $MT<(hM+1)N$, integrality yields all the forbidden prefix bounds simultaneously. The witness need only be an independent list.

## Two cuts per independent position

For a bi-infinite independent sequence define
$$f(i)=\min\{j:x_j\ge x_i+n\},\qquad g(i)=\max\{j:x_j+n\le x_i\}.$$
[Row.cuts and Row.pack](Solution/Packing.lean) prove existence and
$$x_{i+q}-x_i\ge qL+f(i+q)-f(i)+g(i+q)-g(i).$$

One way to read the proof is to give $x_i$ the block $[x_i,x_i+L-1]$ and the two marks $x_i+n-1$ and $x_i+L-n$. The exclusions keep all these occupied sites disjoint. In a gap the counts of these two kinds of marks are the increments of $g$ and $f$. Lean proves the one-gap inequality directly from the two cuts. Multiple advances of one cut cost at least $L$ spacing between successive points. In a gap of length $L+1$, simultaneous advances would cause the isolated difference $2n-L-1$. Summing the one-gap bounds proves the displayed inequality.

Write $D_i=x_{i+q}-x_i$ and $t_i=D_i-n$. Each window is either long, $t_i\ge0$, or short, $t_i=-L-1-s$ with $s\ge0$. For a short window put
$$u=f(i)-1-i-q,\qquad v=i-g(i+q)-1,\qquad
\ell=g(i)-i+q,\qquad e=i+2q-f(i+q).$$
Set $d=L+1-r$. The cut inequality gives $s+d-2\le\ell+e+u+v$, with $u,v\ge0$ and $Lu,Lv\le s$. The adjacent windows have excesses $t_{i-q},t_{i+q}$. A nonnegative $\ell$ forces $t_{i-q}\ge L\ell$, with an additional unit if $s=0$, by the isolated difference. The analogous conclusion on the right uses $e$.

The following table gives the coefficient choices in the local estimate
$$2P+2R_i\le 2cD_i+R_{i-q}+R_{i+q}.$$
Here $R_i=0$ on short windows. It is given in the table on long windows. [cyclic_charge](Solution/Sums.lean) sums the inequality over a period, cancels the shifted terms and gives $PN\le cqT$.

| Condition | $c$ | $P$ | $R_i$ on a long window | Lean |
|---|---:|---|---|---|
| $d\ge4$ | 1 | $n$ | $t_i$ | [body_lower](Solution/Body.lean) |
| $d=3$ | 4 | $4n-L$ | $4t_i+L$ | [border_lower](Solution/Border.lean) |
| $d=2$ | 2 | $2n-L$ | $2t_i+L$ | [edge_lower](Solution/Edge.lean) |
| $d=1$ | 3 | $3n-2L-1$ | $3t_i+2L+1$ | [edge_lower](Solution/Edge.lean) |

For the first two lines retain the signed $\ell,e$ and use $L\ge5$ to absorb the extra $u,v$. For the last two, count how many neighboring windows are long. [exception_charge](Solution/Exceptional.lean) handles 0, 1 and 2 separately. Each neighbor contributes only half its surplus to each side. This prevents double counting. The $d=3$ estimate gives a bound, with no assertion of sharpness.

[Upper](Solution/Upper.lean) supplies the matching special constructions. For $d=2$ use multiplier $(P-(2q+1))/2$ and width $2q$. For $d=1$ use multiplier $3q+1$ and width $3q$. The proofs check modular increments on every forbidden difference. Scaling circular arcs gives the full multiple-color upper bounds. [Formula](Solution/Formula.lean) and [Tail](Solution/Tail.lean) assemble the exact cases and the strict tail.

## Correcting the exceptional branch

When $n+2=qK+L$ and $q\ge2$, put $A=2n-L$, $B=3n-2L-1$, $W=3q-2$, $V=2q-1$ and $P=(3q-1)A-B-1$.

1. [General](Solution/General.lean) proves that $Ai+Bj$ modulo $P$ separates every pair in a $W$ by $V$ rectangle, avoiding both zero and all forbidden differences. For a difference in the open difference rectangle the quotient is in $[-2,1]$. The proof restricts the coefficient of $n+1$ to three levels when the residue is small enough to be forbidden. [Obstruction](Solution/Obstruction.lean) converts such certificates into periodic independent sets and multiple colorings.
2. [Comparison](Solution/Comparison.lean) checks the exact gain identity $nWV-qP=(q-1)((q-2)(L-4)-4)$ and the endpoint test. In particular $m=6,a=154$ admits 532 slots with 8504 labels. This result concerns independent sets and multiplicities. It gives no 16-color ordinary solution.
3. [Cover](Solution/Cover.lean) represents a vertex $x$ by $Ai+Bj\bmod P$. Start at $((W+1)x,-x)$ and translate by lattice vectors $(-VB,VA-P)$ and $(2W,V-1)$. The first reduction puts $2Wj-(V-1)i$ in $[0,P)$. The second puts $i$ in $[0,2W)$. Partition the resulting strip into rectangles, using $2\lfloor j/V\rfloor+\lfloor i/W\rfloor$. The bound and `fixed_quotient_gap` follow with explicit integer arithmetic.
4. [First](Solution/First.lean) and [Counter](Solution/Counter.lean) give the smaller palettes at $(24,175)$ and $(15,145)$ using [checked rectangles](Solution/Rectangle.lean). [CounterFamily](Solution/CounterFamily.lean) gives $2\lceil(86t+139)/7\rceil$ colors for $(10t+15,90t+145)$. [Results](Solution/Results.lean) pairs the specialization $t=7s$ with a uniform lower certificate. It also proves the two individual exact counterexamples and the small-$m$ classification.

## Replaying the lower certificates

[Checker](Solution/Checker.lean) represents a branch by inequalities $x_i+g\le x_j+c$. When a pair meets the interval of banned distances, split into the strict alternatives on its two sides. The isolated distance has an analogous split. The history stores indices and weights in 36-bit words. A leaf follows a path through previous inequalities, inserting the minimum-gap bound between steps, and exceeds $hi$ at its final index. Unused bits supply no proof. Every accepted path is sound by induction. Large trees are broken into lemmas glued by `fork`.

[Line](Solution/Line.lean) checks the entire progression simultaneously. Its parameters are $L=31+140s$, $n=161+700s$, $h=39+172s$. The forbidden endpoints and the minimum gap are affine in $s$. A leaf proves a strictly positive contradiction at $s=0$ with a nonnegative slope, either against the prefix bound or around a closed path. The sample used by [the generator](generate.mjs) only selects splits. [AllQ4](Solution/AllQ4.lean) encodes the uniform proof. The other 22 files named `C<L>_<n>.lean` are constant-parameter trees. All data reductions use the kernel.

[Table](Solution/Table.lean) gives the full list of 63 gaps, proves the count and checks both membership directions for unrestricted $a$. [CompareOld](verification/CompareOld.lean) additionally compares the predicate with the actual earlier program, using the earlier build in a separate check. The main build needs no download.

## Remaining decision procedure

[Finite](Solution/Finite.lean) uses every legal word of length $D=2a$ as a possible history. If the number of such histories is $H$, then $H\le k^D$. A legal word of length $D+H$ contains two equal histories. The intervening positive shift gives a periodic coloring, even if the histories overlap. Restriction proves the converse. [answer_exact](Solution.lean) combines these finite tests with the arithmetic branches and better upper bounds. The exhaustive fallback may be infeasible. Its correctness is a theorem about all inputs, independent of how many searches have actually been run.
