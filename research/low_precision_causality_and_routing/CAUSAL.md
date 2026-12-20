# Precision forced by output prefix invariance in fast matrix multiplication

Research draft, 20 December 2026. All necessity claims below specify the
arithmetic. No claim of priority, peer review, or measured speedup.

**Main distinction.** A formula may read a later row while computing an
earlier output and still cancel its contribution exactly. We impose a
condition on the **computed outputs**, not on which products are allowed.
On a bounded integer grid we can often determine exactly which left sums
must be lossless, even allowing cancellation across products. The key test
uses a one-unit edit of a single later entry. Its effect is independent of
the parenthesization of each signed sum.

For a depth-$L$ recursive rank-seven tree on codes from $-127$ to $127$,
with ternary left forms rounded once and exact right side and decoding,
the optimal peak left significand width is $7+L$. Even with independent
widths for all $7^L$ products, the minimum **average** left width is
$7+5L/7+o(1)$. This optimizes over different rank-seven formulas at
different nodes and over row orders. The arithmetic cost being minimized
is a precision statistic, not running time. Sections 1 to 4 give the exact
scope, including a version with rounded addition trees.

## 1. Model and the first missing integer

Write an exact real formula as

$$
(AB)_{ij}=\sum_{r=1}^R \langle U_r,A\rangle\langle V_r,B\rangle W_{r,ji},
\qquad A\in\mathbb R^{m\times k},\quad B\in\mathbb R^{k\times n}.
$$

Pairings are entrywise. Drop zero terms. Only $U_r$ must be ternary
($0,\pm1$). The left inputs are integers of magnitude at most $M$.
The right linear forms, products and decoding are exact; testing matrix
units $B$ suffices by linearity. Necessity only needs exactness of these
stages on the probes used. Row $i$ is prefix invariant if its computed
value is unchanged whenever only rows $>i$ of $A$ change, for every $B$.

Left term $r$ has a fixed precision $p_r\ge2$, counting the leading bit,
and $2^{p_r}\ge M$. Use binary round to nearest, ties to even, with
adequate exponent range. Either round each exact left form once, or
evaluate it as a tree adding its signed entries once each, rounding at
every addition to the term's precision. A shared subexpression is allowed
if the unrolled tree has this property. The tree need not be balanced.
No repeated leaves within a form, adaptive rescaling, residual correction,
or precision changes inside a term are assumed in this model.

For precision $p$, put

$$
D=2^p,\qquad T=D+1,\qquad d=\lfloor D/M\rfloor .
$$

Integers through $D$ are exact, but $T$ rounds to $D$. A support of
size $s\le d$ never rounds. For a larger support, define the **first-loss
probes** by choosing a set $S$ of $d+1\le |S|\le T$ coordinates, signs
$\sigma_x$, and magnitudes $1\le a_x\le M$ summing to $T$. Such magnitudes
exist since $|S|\le T\le M|S|$. Set $A_x=\sigma_x a_x$ there and zero
elsewhere. If $S$ contains a coordinate in a row after $i$, reduce its
magnitude by one to get $A'$.

Every partial sum on $A'$ is exact at precision $p$ or higher. On $A$ a
precision-$p$ term incurs error $-1$ if $U_r|_S=\sigma$, $+1$ if
$U_r|_S=-\sigma$, and zero otherwise. Indeed, a partial sum can reach
magnitude $T$ only by including **every** active coordinate with aligned
signs. After that, only zeros remain. No higher precision term rounds.
The exact output at row $i$ does not change. Thus a failure of cancellation
gives a literal prefix violation, not just a possible roundoff perturbation.

## 2. Separation theorem and product bound

For each precision $p$ and signed left form $u$ up to overall sign, put

$$
G_{p,u,i,j}=\sum_{r:p_r=p,\ U_r=\eta_r u}\eta_r W_{r,ji} V_r,
\qquad \eta_r\in\{-1,1\}.
$$

The representative can be chosen arbitrarily. Call the group dangerous
for row $i$ if $u$ reads some row $>i$ and $|\mathrm{supp}(u)|>d$.

**Theorem 1 (output criterion).** Prefix invariance is equivalent to
$G_{p,u,i,j}=0$ for every dangerous group and every $j$, under either of
the following conditions:

1. Each left form is rounded once and $M\ge16$. No rank, support size or
   dimension restriction. Section 5 proves the large-support step.
2. For each precision, either all its support sizes are at most $T$, or
   its number $R_p$ of terms is strictly less than $2^{T-d}$. Use either
   rounding model in Section 1. Equal signed forms in the same precision
   must use identical trees up to overall sign, **or** their $V_r$ must
   be linearly independent within each such class. The latter alternative
   includes distinct left forms. No tree matching is needed for the
   single-precision necessity direction.

In particular, with the stated independence, a term that reads a row
after one it feeds must have

$$
p_r\ \ge\ \left\lceil\log_2(M\,|\mathrm{supp}(U_r)|)\right\rceil. \tag{1}
$$

This is also sufficient. A term reading no later row may stay at input
precision, even if it rounds. That can hurt accuracy without hurting
prefix invariance.

**Proof for case 2.** Start with the lowest precision. By Section 1, for
every allowed probe the signed sum of $W_{r,ji}V_r$ over all matching
terms of this precision must vanish. All higher precisions are exact on
the probe. Fix a dangerous form $u$ and anchor $d+1$ of its nonzero
coordinates including a later coordinate. Orient all matching forms to
agree with $u$ on the anchor, absorbing the sign into their matrix weights.
The anchor test gives total weight zero. Extending the anchor specifies
any additional nonzero signs on up to $t=T-d-1$ coordinates. These
cylinder sums also vanish. Zero specifications follow by subtracting
the two nonzero choices from the unrestricted sum, one coordinate at a
time. Thus every marginal on at most $t$ remaining coordinates is zero.

If all support sizes are at most $T$, simply start with the largest
dangerous supports and descend: a test on an entire support includes
only its own signed class and already eliminated strict supersets.
Otherwise use this elementary support lemma:

> A nonzero signed weight on a finite product alphabet with all marginals
> through order $t$ zero has at least $2^{t+1}$ distinct nonzero atoms.
> For $t=0$ use zero total weight. For $t>0$ split on a coordinate
> separating two nonzero atoms. At least two slices are nonzero, each
> has zero marginals through order $t-1$, and their supports are disjoint.
> For matrix weights apply the scalar proof to any nonzero entry.

The anchor has at most $R_p<2^{t+1}$ atoms, so even its individual signed
classes have zero weight. In fact if a class is nonzero, one can find
a violating probe of size at most $d+1+\lfloor\log_2 R_p\rfloor$ under
the count condition, by applying the lemma at that smaller order.

Classes with zero weight cancel at every input when they compute the same
rounded function up to sign. Under independence the offending output
coefficients themselves vanish. All other classes of this precision
contribute zero **error difference** on every suffix edit: they are
lossless or use no later rows. Subtract the exact formula from the
computed one and repeat the argument in increasing precision. This also
proves sufficiency. Independence gives (1) by taking the earliest output
row fed by the term. The proof for a single precision up to the zero
weight condition used no equality of evaluation trees. □

For a uniform precision the first-loss proof also works with symmetric
integer saturation at $D$ in place of binary rounding, using $T=D+1$.
This is not a statement about wrapping arithmetic or a final modular
decoder. In particular it tests the full signed code range $M=D=127$.

**Corollary 2 (work versus precision).** Let $\rho_r$ be the number of
distinct rows touched by $U_r$, $s_r$ its support size, and $d_r$ the
corresponding exact capacity. Under Theorem 1,

$$
mkn \ \le\
\sum_{s_r\le d_r}\rho_r+\#\{r:s_r>d_r\}
\ \le\ \sum_r\min(m,d_r). \tag{2}
$$

To see this, fix row $i$. Stack the coefficients for inputs $E_{i\ell}$
and outputs $(i,j)$ as a matrix with rows $(\ell,j)$ and columns the
coordinates of $B$. Exact multiplication gives $I_{kn}$. Each term gives
rank at most one, with right vector $\operatorname{vec}(V_r)$. Terms
with $s_r>d_r$ reading a later row cancel in signed groups by Theorem 1.
Those reading only earlier rows have zero coefficient at $i$. Thus such
a term can count only at its last input row. Lossless terms can count
at most $\rho_r$ times. Sum the rank inequalities over $i$.

When $d=1$, even output-only invariance forces $R\ge mkn$; the classical
formula attains equality. For $M=2^b$ and common $p=b+g$, (2) gives
$R\,2^g\ge mkn$. The uniform bound is not asserted sharp for every $g$.
For a budget $R<mkn$, at least $mkn-R$ units of extra row capacity are
necessary. The model excludes extra residual channels and their products.

**Extension to internal mixed precision at the first threshold.**
Suppose $d=1$ and each read-once binary tree has nodes at $p$ or higher,
with no rounding below $p$. Cut at the topmost $p$-rounded nodes, taking
uncovered single leaves as additional pieces. Count $H$ additions above
the cut, summed over the unrolled trees. The $R$ trees have $R+H$
pieces. On a first-loss test all ancestors above a cut are exact: a
rounded aligned piece only decreases the absolute mass. A cut piece
has exactly the error rule of Section 1, even if descendants are wider.
Apply the single-precision necessity proof to these signed pieces with
their parent product's $V,W$, provided their count or sizes satisfy case
2. The exact formula splits linearly into the pieces. The rank proof
then gives **$R+H\ge mkn$**. This counts wide joins with multiplicity,
not distinct hardware additions in a shared DAG.

## 3. A sharp law for recursive rank-seven algorithms

Consider full depth-$L$ recursion on $2\times2$ blocks, with any exact
real rank-seven formula at each node. The left forms are ternary at
each node, and the scalar formula has the usual Kronecker path factors.
Allow a common arbitrary order of the physical input and output rows.
Round each flattened left form once at its own width, or use the
read-once version of Theorem 1 when its size or count condition holds.
Assume $M=127$, $p_r\ge7$. The right forms, products and decoder stay
exact. Widths describe individual left operands, not total storage for
intermediate sums.

**Theorem 3.** Among these algorithms the minimum peak $p_r$ is $7+L$.
For a uniform random leaf the minimum mean width satisfies

$$
7+\frac57L-2L(6/7)^L
\ \le\ \min\mathbb E p_r\
\le\ 7+\frac57L-\frac{3L\,4^{L-1}}{7^L}. \tag{3}
$$

In particular the leading coefficient $5/7$ and the additive constant
7 are sharp in the once-rounded model. For read-once trees the same
finite-depth bounds hold, for example for every $L\le45$, since
$7^{45}<2^{128}$ and $T-d\ge128$ at all $p\ge7$.

**External algebraic input.** Use de Groote's classification as stated
in [Chiantini, Ikenmeyer, Landsberg and Ottaviani, Theorem 3.2 and
Proposition 4.1](https://arxiv.org/html/1610.08364v1). The complex orbit
statement suffices. In the standard trace formula one term has three
invertible legs and the other six have rank-one legs. On any fixed leg
the six are projectively distinct outer products; their first directions
are three distinct lines each occurring twice, as are their second
directions. These observations follow directly from the seven displayed
products in Section 2 of that source. Invertible changes of basis, trace
role permutations, transposes and term scalings preserve them. Each
term also has nonzero trace contraction $\operatorname{tr}(U_r V_r W_r)$:
2 at the central term and 1 at each other term, invariant by the same
actions. In particular the left and output row sets intersect.

**Proof.** Distinct paths give nonproportional left forms, by the first
different factor and uniqueness of pure tensor factors up to scalars.
The path taking the invertible term at every node has an invertible
left factor and an invertible output factor. It reads and feeds every
row. Its support is at least $2^L$, so (1) requires $7+L$ bits for
$L\ge1$. Ordinary Strassen has at most two left entries per local
product, attaining this peak. Depth zero needs seven bits.

Give each local invertible term score 1. Score each rank-one left leg
by the number of its two directions that have both coordinates nonzero.
Its support is exactly two to that score; the central support is at
least two. At most two of the three distinct lines can be coordinate
axes on each side. The seven scores therefore sum to at least
$1+2+2=5$. For a path with score sum $J$ we have $s_r\ge2^J$. A
uniform leaf has $\mathbb E J\ge5L/7$, even for node-dependent choices.
Any path with a central term has at least two common input/output rows:
choose a common digit at every other level and either digit at that
level. In every order this forces a later read. By (1), $p_r\ge7+J$.
At most $6^L$ paths avoid central terms, and each has $J\le2L$.
This proves the lower estimate.

For standard Strassen in natural order the seven terms have support
enumerator $2+5z$, where $z$ marks a two-entry left form. The terms
whose last input row does not exceed their first output row are exactly
II, III, V, VI, with enumerator $1+3z$. At each digit the last input
is at least the first output because their row sets meet. In lexicographic
order a path is safe precisely when every digit is safe. Thus the
dangerous-path enumerator is

$$
(2+5z)^L-(1+3z)^L.
$$

A path marked $z^a$ has $2^a$ entries. Assign $7+a$ bits if dangerous
and 7 otherwise. Differentiating at one gives the exact minimum total
extra bits for this particular ordered formula:
$5L7^{L-1}-3L4^{L-1}$. This proves the upper estimate. □

The same proof works with $M=2^b$ or $2^b-1$ for $b\ge5$, replacing 7
by $b$ and adjusting the finite-depth size condition. Asymptotic claims
assume unbounded exponent range.

**Explicit one-bit failure, without classification.** In standard
Strassen take $B=E_{11}$ and diagonal $A$. Only products I and IV per
level contribute to output $(1,1)$, by inclusion-exclusion on the
diagonal. For $L\ge2$ take diagonal entries $1,64,\ldots,64,127$;
their sum is $2^{L+6}$. Increment just the second entry by one. The
entire exact product stays $E_{11}$. At common precision $p=L+6$ the
all-I sum loses one, every strict subset is exact, and the computed
entry goes from **1 to 0**. At depth one use $(2,126)$ followed by
$(2,127)$, giving 2 to 1. The example also works with rounded read-once
trees. It does not assert a probability of error on real text.

## 4. The 248-term formula

Use the [archived formula](../../fmm/.local/github-fmm/astra-research/branches/neon-square-hunt/7x7x7_m248_ZT.fmm)
in [the previous witness convention](PREFIX.md). For each of six trace
roles all equal-left classes have one or two terms; in each pair the
right factors are independent by an exact Gram determinant. Largest
support over roles is 37, far below $T=129$ already at $p=7$.
Thus (1) is necessary and sufficient even with arbitrary read-once
association at the assigned term precision.

For $M=127$, set the minimum width to 7 on safe terms and to
$\lceil\log_2(127s_r)\rceil$ on the others. Here are exact counts of
terms requiring more than each specified significand width. Row numbers
are one-based. Roles 0, 2, 4 are $(U,V,W)$ and the next two cyclic
rotations. Each following odd role swaps the first two and transposes
all three. Orders are the old row labels listed in new chronological order.

| Role and order | Sum above 7 bits | Peak | >7 | >8 | >9 | >10 | >11 | >12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 0, natural | 457 | 12 | 179 | 142 | 93 | 33 | 10 | 0 |
| 0, 4 5 2 1 6 3 7 | 416 | 12 | 169 | 128 | 84 | 27 | 8 | 0 |
| 4, 1 2 3 5 6 7 4 | 455 | 13 | 179 | 147 | 81 | 42 | 5 | 1 |
| Separate minima over all 30240 | 416 | 12 | 168 | 128 | 76 | 27 | 5 | 0 |

The last row is not a joint optimum. In particular **no** tested
ordering works at uniform FP16 left precision (11 bits), even if the
right side and decoding are exact. In the natural labeling precisely
ten left forms need promotion above FP16; promoting those to FP32 is
sufficient for **prefix invariance**, not exact multiplication. Two
other forms need promotion for full losslessness at the left input.
The result concerns integer-valued inputs, not arbitrary FP16 reals.

## 5. Removing the term-count condition for one final rounding

Here is a separate proof of case 1 of Theorem 1. It uses the periodicity
of the error on a binary exponent interval to distinguish even a mixture
of widths. Assume $M\ge16$. Fix $i,j$ and subtract the exact formula;
its error must also be prefix invariant. Descend by **support size**,
not precision. Consider a support $S$ of size $s\ge2$ meeting a later
row. All error terms with strict superset support have already cancelled
in signed classes by induction. Terms with $2^p\ge sM$ have zero error
on this support.

Take any odd-cardinality $J\subseteq S$, writing $r=|J|$. For each
precision define a matrix weight and an odd integer-argument function

$$
c_p=\sum_{a:p_a=p,\ \mathrm{supp}(U_a)=S}
       \left(\prod_{x\in J}U_{a,x}\right) W_{a,ji} V_a,\qquad
f(x)=\sum_{p:2^p<sM} c_p\,(\operatorname{RN}_p(x)-x).
$$

Let $E$ denote forward shift by 1, $O_a=E^a-E^{-a}$ and
$D_a=E^a+E^{-a}-2$. Then for **every** choice $1\le a_j\le M$,

$$
\left[\prod_{j\in J}O_{a_j}\prod_{j\in S\setminus J}D_{a_j}\ f\right](0)=0. \tag{4}
$$

Indeed, take the indicated differences in **separate input coordinates**
with all other entries zero. A later coordinate kills the prefix-invariant
error, and any missing coordinate kills a smaller or incomparable support.
On a term with support exactly $S$, flipping the sign of its coefficient
negates the odd difference and preserves the even one. This gives precisely
the character in $c_p$. Use each matrix unit $B$ to obtain (4) entrywise.

Write $Z=E+E^{-1}$.
The ratios $O_a/O_1,D_a/D_1$ are monic polynomials in $Z$ of degree
$a-1$ by the two-step shift recurrence. Products of the $s$ ratios
therefore span degrees $0$ through $s(M-1)$, taking a monic product of
each degree. The sequence $h=O_1^r D_1^{s-r} f$ is even, so vanishing
of all $(Z^j h)(0)$ in this range implies $h(j)=0$ for
$|j|\le s(M-1)$ by triangularity. Now

$$
O_1^r D_1^{s-r}=E^{-s}(E-1)^{2s-r}(E+1)^r.
$$

Thus on the full interval $[-sM,sM]$, $f$ is the restriction of a
two-sided sequence $F$ satisfying the order-$2s$ recurrence with
characteristic polynomial $(E-1)^{2s-r}(E+1)^r$. Indeed the recurrence
holds at every start from $-sM$ through $sM-2s$, and both end
coefficients are nonzero. Extend uniquely in both directions.

Take the largest power of two $H\le sM/2$, so $H>sM/4\ge4s$.
On the integer points of $[H,2H]$, binary rounding at precision $p$
is nearest rounding to the uniform grid of spacing $2H/2^p$,
including the endpoints. Its **error** repeats with twice that
spacing to preserve ties to even. If the spacing is at most one the
integer error is zero. Since $2^p\ge M\ge16$, all these periods divide
the common integer $P=H/4$. Hence $F(x+P)-F(x)$ vanishes on at least
$2s$ consecutive integers in this interval. It satisfies the same
recurrence, so vanishes everywhere. A periodic solution of this
recurrence has only the two frequencies $1,-1$: equivalently,
$\gcd(z^P-1,(z-1)^{2s-r}(z+1)^r)$ divides $z^2-1$. Thus $F$ has
period two. Its agreement with the odd $f$ at $-1,0,1$ forces $F=0$.

If some $c_p\ne0$ among the unsafe precisions, take the smallest such
$p$ and evaluate at $2^p+1\le sM$. Higher widths have zero error there
and this width has error $-1$, contradicting $f=0$. Hence every unsafe
width has zero coefficients for **all odd characters**. On the sign
cube, odd characters span all functions antisymmetric under global
negation (by the ordinary orthogonal sign basis). The weight at each
orientation therefore equals the weight at its negative, precisely
$G_{p,u,i,j}=0$. This closes the descending induction. □

## 6. Exactness on both operands and a constructive decoder

**Corollary 4.** To characterize equality with the mathematical product
on the whole integer box, run Theorem 1 with every input coordinate
designated forbidden for the **error**: exactness requires the error
to be zero, so every first-loss test and every mixed difference is
available, regardless of row. The criterion is now $G=0$ for **all**
unsafe supports at every output. If both operands use ternary forms
and are rounded, apply necessity separately with the other operand a
matrix unit (so its forms remain exact). For distinct left forms and
distinct right forms up to sign, or with independent opposite factors
in each class on both sides, every unsafe term must therefore be
promoted. Conversely, with those promotions both operands are exact.
No general sufficiency is inferred for two-sided cancellation among
dependent duplicates.

In particular for recursive rank-seven trees ternary on both inputs,
the minimum mean **sum of both significand widths** for full equality
on the $M=127$ box is exactly

$$
14+\frac{10}{7}L .
$$

Indeed, each leg separately has expected score at least $5L/7$ in the
proof of Theorem 3. No path is exempt for exactness. Standard Strassen
has exactly five two-entry and two one-entry forms on each input and
attains both minima simultaneously, assigning $7+a$ bits to a support
of size $2^a$. This uses separate widths per operand and leaf, not
a common hardware multiplier width. The same restrictions on arithmetic
and tree size as in Theorem 3 apply.

### A full-range construction with 248 length-five dots

In the original orientation, restrict the operand choices to FP16 or
FP32. Precisely **12 left and 11 right** forms have size above 16.
The two lists are disjoint. By Corollary 4 these 23 promotions are
necessary for all-input exactness in this fixed formula, and not just
a convenient bound. With a single matrix-unit probe in the other
operand the first-loss tests at $T=2049$ are exact even under ordinary
FP32 products and signed FP32 decoding: every partial sum has magnitude
at most $248\cdot2049<2^{24}$. This also applies in a longer dot with
zeros elsewhere. No decoder can hide a first-loss discrepancy merely
by reordering those FP32 additions.

For sufficiency the accumulation matters. Write the inputs as $h$ pairs
of $7\times7$ tiles $A_t,B_t$ and compute $\sum_t A_t B_t$. Equivalently
concatenate them as $7\times 7h$ by $7h\times7$. Evaluate each of the
248 encoded dot products in FP32, widening all operands before multiplying.
For each output choose its own order of signed dot products from
[decode5.json](decode5.json), with one-based term indices, row-major
outputs. The `wide` lists specify the left and right promotions. The
certificate checks every partial decoding sum, not just the final value.

For a prefix $P$ of one output order form the integer matrix

$$
K_P=\sum_{r\in P}W_{r,ji}\operatorname{vec}(U_r)\operatorname{vec}(V_r)^T.
$$

The **sum of absolute entries after collecting coefficients** never
exceeds 208. The largest individual product support product is also 208.
Therefore every exact dot prefix and every exact decoding prefix has
absolute value bounded by

$$
h\,127^2\,208\ \le\ 16\,774\,160 < 16\,777\,216=2^{24}
\qquad(h\le5).
$$

Induction over operations proves exact FP32 evaluation, assuming
ordinary correctly rounded FP32 multiply/add or FMA with the certified
order. The recovered values are exact integers; no bit convention for
signed zero is required. This gives 1240 scalar multiplications versus
1715 classical for $h=5$, **excluding** the work of preparing and
combining the forms. It is not a runtime improvement claim.

The bound on $h$ is sharp for requiring every one of these 248 dots to
be stored exactly in a single FP32 number. Term 190 has maximum support
product 208. In five positions align signs to attain maxima $a,b$ of
its two sums. In the sixth reduce each even maximum by one, keeping
each odd maximum. This is realizable by changing one code per even
maximum. The resulting dot is the odd integer 20,124,675, which FP32
cannot represent. This does not rule out splitting the dot or a different
decoder with residuals.

## 7. Beyond ternary coefficients: a different, scale-separated obstruction

Here the input range changes. Assume binary powers of two with unbounded
exponents are allowed as inputs. This is **not** a finite BF16 claim.
Consider $R$ product channels with left scalar encoders $a_r(A)$ and a
fixed right response $v_r(B)$, followed by linear decoding with arbitrary
real coefficients. Products and decoding are exact. Each left encoder
is either an arbitrary real linear form rounded once to a fixed finite
significand, or a signed read-once addition tree on individually scaled
entries with nonzero real scalings. In the tree, round each scaled leaf
and addition to a fixed finite precision per gate; use nearest binary
rounding, unbounded exponents, and no constant offsets. Right responses
need not be linear; only their values on the $kn$ matrix units matter.

For row $i$, later-row array $Z$ and positive dyadic $t$, define a
$kn\times kn$ test matrix from the computed output $F$:

$$
H_i(Z,t)_{(\ell,j),(b,c)}
=\frac{F_{ij}(Z+tE_{i\ell},E_{bc})-
        F_{ij}(Z+(t/2)E_{i\ell},E_{bc})}{t/2}.
$$

**Theorem 5.** There are later-row arrays $Z_i$ with all earlier and
current entries zero and a common arbitrarily small power of two $t$
such that

$$
\sum_i \mathrm{rank}\,H_i(Z_i,t)\le R,\qquad
\sum_i\|H_i(Z_i,t)-I_{kn}\|_F^2\ge mkn-R. \tag{5}
$$

Consequently prefix invariance and nonsingularity of every clean
$H_i(0,t)$ for all sufficiently small powers of two force $R\ge mkn$.
It suffices, for example, that each clean test matrix have operator
distance strictly less than one from identity. Without this fidelity
condition a zero-output circuit would be prefix invariant. More generally
if $R<mkn$ and the combined clean Frobenius error is $\epsilon$ (root
of the sum of squares), the corresponding combined change in the test
matrices caused by later rows is at least
$\sqrt{mkn-R}-\epsilon$.

**Proof.** For each $i$ give the later entries distinct powers
$2^{-K},2^{-2K},\ldots$ in fixed order. Pick $K$ sufficiently large.
Every exact linear form touching the suffix then has a nonzero suffix
value, by dominance of its first nonzero coefficient. With a small
positive perturbation $tE_{i\ell}$ a single final rounding is eventually
constant as $t$ decreases, even if the limiting value is a midpoint:
the approach is from a fixed side. This is why two positive scales,
not one scale and zero, occur in the test.

For a read-once tree, every subtree touching the suffix has a nonzero
value on it for large $K$. More precisely its first suffix leaf dominates:
its magnitude is bounded above and below by positive gate-dependent
constants times that leaf's power of two, by induction. At a binary
join the two earliest nonzero suffix leaves, if present, have distinct
indices. In the presence of $tE_{i\ell}$ the subtree becomes constant
and nonzero for sufficiently small positive $t$: two suffix children
are eventually constant, and adding a vanishing child to a nonzero
constant has a fixed one-sided rounding. At a midpoint the resulting
constant may differ from the value at zero but is still comparable in
magnitude. A child with only the current probe is zero or a fixed
multiple of $t$ by power-of-two equivariance. These arguments hold
simultaneously for finitely many gates and probes by first taking $K$
large and then $t$ small. Read-once excludes two copies of the same
dominant leaf cancelling inside one term.

Thus channels reading the suffix have zero two-scale difference.
Channels ending before $i$ have zero difference too. The remaining
channels, ending exactly at $i$, contribute rank at most one each:
the vector indexed by $(\ell,j)$ of decoded left differences times
the vector of $v_r(E_{bc})$. These channel sets are disjoint across
rows. This proves the rank bound. A rank-$q$ square matrix of side
$kn$ has squared Frobenius distance at least $kn-q$ from identity
by restricting to its kernel. Summing, and then using the triangle
inequality, gives the other claims. □

This result is independent of Theorem 1. It covers arbitrary fixed real
coefficients but requires separated scales; it does not give a practical
exponent range for them. Neither proof covers unrestricted rounded DAGs
with cancellation inside a left form or general nonlinear decoding.

## 8. Verification and prior work

From this directory with assertions enabled:

```sh
../../hubble/.venv/bin/python -B causal.py
../../hubble/.venv/bin/python -B decode.py
python3 -B metal_check.py
```

The first two scripts need NumPy. The last needs PyTorch with MPS and
NumPy. [causal.py](causal.py) verifies the archived tensor, role and row
counts, one-bit demotions for six natural orders, 128 schedules on a
small Strassen input box, the enumerators through depth four, diagonal
probes through depth nine and 21 finite column-rank checks for Section 5.
[decode.py](decode.py) checks the saved schedules using integer coefficient
matrices and 25,088 CPU output entries. `--generate` reruns the order
search. [metal_check.py](metal_check.py) uses FP32 sums, selected FP16
casts, FP32 products and ordered FP32 additions on Apple M4. Among 50,176
entries in 1,024 deliberately mixed random and adversarial cases, the
certified schedule gave zero integer errors and zero changes among 14,336
compared prefix entries. Narrowing every encoded operand instead gave
368 errors and 65 prefix changes. These are test counts, not workload
frequencies. Finite checks are not proofs of the general theorems.

* [Xie et al., Theorem 1 and Proposition 1](https://arxiv.org/html/2609.39816v2)
  give the product-by-product structural obstruction and a sufficient
  bounded-code certificate. They also treat corrections. Here the new
  question is what is **necessary from actual rounded output equality**
  despite possible inter-product cancellation, in the specified models.
  The structural row rank argument after separation is closely related
  to their Appendix A.
* [Miller, 1975](https://doi.org/10.1137/0204009) concerns a strong
  numerical stability requirement, not these particular prefix probes.
  [Liu, Proposition 3](https://arxiv.org/abs/2612.21447) uses independent
  perturbations at products, exact linear operations and Frobenius
  coefficient tolerance. Its one-bit result has a different contract.
* The marginal-support lemma is a standard null-design argument; compare
  [trade volumes](https://arxiv.org/abs/1810.02296). The rank-seven
  classification is an external mathematical input, not a finite check.
* [Earlier local note](PREFIX.md): single rounding on small floating
  probes. This draft uses a different grid and does not replace the
  earlier sign-reversal witnesses.

The priorities for independent review are the mixed-width recurrence,
the orbit-to-score deduction, and the scope of the read-once assumption.
The literature check is targeted, not exhaustive.
