# Many-diagonal exact aggregation reaches the incidence flattening leading constant

This is an ordinary exact, signed-ternary construction over any
associative unital ring, not an interpolation or border construction.
For square label fields q=3^(2m), it yields a width-two affine-incidence
algorithm with (q^3+O(q^3log log q/log q)) ordered data
products. The affine-incidence mask is exactly (y=ax+b) of the pinned
commit, with unrestricted independent data for each of the q² lines
and q² points. Over a field its output flattening lower bound is q³,
so the leading constant 1 is optimal for this operator. All formulas
below are ordinary finite circuits for the given label field.

The dense counterpart is discussed separately in
MULTI-DIAGONAL-DENSE-COROLLARY.md. Do not equate this width-two result
with dense square matrix multiplication or a general exponent claim.

## 1. k+1 private gates; literal same two cross gates

For (k) distinct input rows (L_i=(a_i,b_i)) and (k) distinct
input columns (Q_i=(u_i,v_i)), the desired matching consists only
of (d_i=a_i u_i+b_i v_i), i=1,…,k. Letters here are data in the
ring, not labels. Let (A=sum_i a_i), (U=sum_i u_i), and use

    P0 = A U,
    Pi = (A−a_i+b_i)(U−u_i−v_i)       for 1≤i≤k.

These are k+1 bilinear products. Expanding in the indicated order,

    P0−Pi = d_i + Σ_{j≠i} (a_i−b_i) u_j + Σ_{j≠i} a_j (u_i+v_i).

Thus for an ordered cross-pair (L_i,Q_j), j≠i, the only corrections
are the two *literal*, order-preserving products (H_0=(a_i-b_i)u_j)
and (H_1=a_i(u_j+v_j)). Their negative values are routed to outputs
i and j respectively. If the same cross-pair occurs in many matchings,
compute H0,H1 once, independent of the matching, ordering, colors or
label offsets. The subtraction routes to one distinct desired output in
each role. All output matches are disjoint globally by §3. Coefficients
are signed ternary: private sums contain any data coordinate at most
once (distinct rows/columns), and one correction gate cannot occur twice
in a fixed output because its row/point ordered pair is fixed and its
output belongs to only one matching. No data division or multiplication
with a B symbol preceding an A symbol occurs. This exact tape is how
the global sparsity is converted into rank, not a local rank claim
for free-standing arbitrary diagonals (its cross errors are billed).

## 2. A small universal set of hole types

Let r=sqrt(q), f(a)=−bar(a), with conjugation x↦x^r over F_r.
Choose a d-dimensional F₃-linear subspace (V⊂F_r) and put k=3^d.
Choose a set S⊂F_q of column-difference types with the property:

    For every t∈F_q some s with N(s)=1 has t+f(s)V* ⊂ S,
    where V*=V minus zero.

For a fixed t, the circles N(s)=1 contain r+1 elements, and
directions s and −s generate the same punctured set of k−1 elements.
The resulting (r+1)/2 punctured sets are pairwise disjoint:
a common element from directions s,s' would imply
f(s')/f(s)∈F_r*, hence s'/s∈F_r* and norm one, which implies ±1.
Choose each element of S independently with probability ρ. The
probability of no successful direction for t is
((1-ρ^{k-1})^{(r+1)/2}).
Set (ρ=q^{-1/(4(k-1))}): union bound over all t is
(q exp(-q^{1/4}/2)=o(1)). Also
(Pr(|S|>2ρ q)≤1/2) by Markov, so for large q a single S of
size ≤2ρq satisfies all types. This proves an exact finite
combinatorial existence result, not a random evaluation algorithm
with chance of error. A deterministic conditional-expectation
variant sets each membership bit while minimizing
(sum of conditional failure probabilities) + E[|S|]/(2ρq),
initially <1 for q sufficiently large. Per fixed t its conditional
failure probability is a product over disjoint punctured sets, so
computed exactly with rational ρ rounded up by <2 to a dyadic value.
The final potential <1 guarantees no failed type and set size <2ρq.
An exact verifier simply checks the property at all t. Exhaustive
finite search alternatively suffices for existence of the circuits.

## 3. Complete quotient and physical partition

The type of slope–abscissa pair (a,x) is (t=x-f(a)), and
each type has q such pairs. Given its chosen s, partition the q
line slopes into cosets a0+sV. For each coset set (a_i) to its k
members and (x_i=f(a_i)+t). This is affine on that coset:
(x_i=c a_i+n), where (c=f(s)/s) and
(n=f(a_0)+t-c a_0); it uses f(λa)=λf(a) for λ∈F_r.
For each intercept parameter (β∈F_q), choose the matching

    line L_i=(a_i,b_i),      b_i=β−n a_i−c a_i²/2,
    point Q_i=(x_i,y_i),     y_i=a_i x_i+b_i.

The /2 here is **only finite-label arithmetic** in odd
characteristic. The k rows and k points are distinct because f is a
bijection and coset members are distinct. As β varies, every
intercept for each fixed diagonal quotient pair appears once. Since
t and the slope partition already cover all q² quotient pairs once,
the matchings partition all q³ original physical incidences without
overlap. This does not assume the rectangular hull of the matching
is an allowed output block.

For a cross-pair (L_i,Q_j) the column-difference type is
(x_j-f(a_i)=t+f(s)lambda) for some (lambda∈V^*), hence in S.
Its incidence offset satisfies, exactly,
```text
y_j-a_i x_j-b_i
 = (a_j-a_i)(c a_j+n)+(b_j-b_i)
 = c(a_j-a_i)^2/2
 = -lambda^2/2 .
```
This is nonzero and belongs to fixed
(D={-lambda^2/2:lambda∈V^*}), with (|D|=(k-1)/2);
N(s)=1 was used in the last step. Across all matchings each cross
coordinate therefore lies in the same explicitly bounded correction
pool (type in S, offset in D). For each such type and offset there
are exactly q² row/point coordinates: choose a,b, the type fixes x
and the offset fixes y. Overbilling every pool point gives the total

    R ≤ (k+1)q³/k + 2 q² |S| |D|
      ≤ q³(1+1/k+(k−1)|S|/q).

There is no double counting of an output and no claim that the
correction pool is all used. Every output uses one private matching,
plus some of the shared correction products on the pool. At the
field level the flattening lower q³ follows because each output
row has two distinct coefficient monomials never shared by another
output.

## 4. Quantitative asymptotic and replay

Take k to be the greatest power of 3 ≤log q/(16 log log q), for
sufficiently large q. Then k=Θ(log q/log log q), d≤m so the
required V exists, and (ρ≤(log q)^{-4}), where using
((k−1)) rather than k only strengthens the estimate. The residual
overhead (2(k−1)ρ=o(1/k)). The dyadic rounding changes no order
and exceptional small q may be treated classically or by the
earlier 3/2 Hermitian algorithm. At any *fixed* k the same proof gives
leading constant (1+1/k) and every gate has locality at most k in
both inputs, attaining the companion exact locality lower bound's
leading term. Neither limit changes the width of the data product,
which remains 2.

Run:
    PYTHONDONTWRITEBYTECODE=1 python3 replay_multi_diagonal.py

The replay checks every ordered coefficient of the local tape for
k=3,9,27; the k=3 geometric/physical fixtures at q9,q81 and the full
q729 quotient; all 531441 physical outputs at q81 on M₂(Z).
It additionally replays all q translated masks together at q9
and an independent dense construction. These small random-set finite
scouts do not beat earlier 3/2 constructions; they certify the tape
and geometry, while the asymptotic inequality requires large q and
follows from the uniform disjoint-candidate bound in §2.

Audit targets: (i) expand the ordered k+1 tape with both cross roles
and check those correction factors and signs are literally identical
when a cross-pair recurs; (ii) check the norm-one disjoint family and
conditioned union bound, then separately verify intercept labels,
q³ partition, formula for cross offsets and bank size. Dense transfer
and its separate comparator have their own proof and check file.
