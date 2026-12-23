# Exact no-spill workspace frontiers for tensor-product decoders

Research manuscript prepared for review. Verification material is in the
accompanying README. This is a general decoder theorem with
a fixed-formula matrix-multiplication application, not a new unconditional
exponent for arbitrary matrix multiplication.

**Abstract.** We determine the optimal exponential tradeoff between work and
writable workspace for a class of tensor-product linear maps with read-only
input and write-only output, allowing arbitrary output order and input
rereading. For small rectangular factors satisfying a finite pivot-neighborhood
test, a product-support inequality gives a type-specific deletion rank. Its
optimal cost is the entropy dual of a uniform covering by input cones. The
same theorem allows mixed full-spark rectangular factors, even with both
expanding and contracting orientations; a rank-capacity knapsack and a mixed
coefficient filtration give the combined frontier. It contains Boolean zeta's
exact curve, all invertible binary kernel mixtures, and the standard Strassen
decoder over every field. For actual \(n\times n\) multiplication we prove the
standard native multiplication-count frontier for oriented bilinear schedules
whose gates stay in the specified native span. An independently developed
raw-input compiler matches total work on a stated workspace interval. An
explicit other rank-seven physical gauge beats the standard native frontier
at one workspace, showing why the fixed-span qualification is essential.

## 1. Models, definitions and main theorem

For a fixed field, scalar inputs of a linear map are read-only random-access
words. Repeat reads count, final indexed outputs are emitted once and cannot
be reread, and there is no writable spill. Charge reusable state (including
adaptive information and addresses when relevant). Formal arithmetic lower
bounds permit rational state at fixed query/write schedules, using formal
correctness. Uniform linear upper bounds count reads, scalar work and final
writes, up to subexponential factors. Over a fixed finite field, classical
adaptive expected queries and quantum additive-word queries with classical
indexed outputs and a fixed worst-case query budget have the same query
lower, on uniform independent scalar input with whole-answer success at
least \(2/3\). Relative to these query models, final writes are a separate
work floor. No raw-\(A,B\) adaptive/quantum conclusion is being asserted.

Use bounded-shape factors and exponential workspace at a fixed normalized
scale, allowing subexponential slack including index computation. We state
the frontiers on interior fixed exponents and take the continuous endpoint
rates, not a finite-constant register claim or a moving-boundary theorem.
All logarithms below are base two.

**Sparse block.** For a full-row-rank decoder \(C\) with no zero columns,
let \(n(E)\) count the union of input supports of physical rows \(E\).
In an order on the physical rows, let \(L_C(Y)\) be the leading-index set
of the subspace of its row code supported on input labels \(Y\).
Require the finite condition
\[
                            n(L_C(Y))\le |Y|\quad\text{for all }Y.       \tag{F}
\]
Different factors may use different physical orders. Let \(A\) be a tensor
product from a fixed finite palette of such \(C\)'s, with output and input
dimensions \(M_A,R_A\). For any \(\beta\in(0,1]\), put
\[
 F_C(\beta)=
 \max_{\nu\ge0,\ \nu(E)\le n(E)^{1/\beta}\;\forall E}
                    \sum_i\nu_i^\beta .
\]
On exponential scale the sharp scalar decoder work is
\[
 T_A(U)=
 \sup_{0<\beta\le1} U^{-(1-\beta)}\,\prod_{C_j\ {\rm in}\ A}F_{C_j}(\beta),
       \qquad 1\le U\le M_A,                                        \tag{1}
\]
where equality of rates permits \(2^{o(k)}\) factors for depth \(k\)
and limiting symbol proportions. At \(U=1\) this rate is the direct singleton
sum \(Q_A=\prod_j\sum_i n_j(\{i\})\); at or above \(M_A\) it is \(R_A\).
These claims assume the family scale is the total number of factors, and
subexponential minorities can be treated directly.

**Dense block.** Let \(D\) independently be a tensor product of full-spark
rectangular matrices (every nonempty square submatrix of a factor is
nonsingular), with shapes \(m_i\times r_i\), and global output and input
counts \(M_D,R_D\). Either orientation is allowed. Set \(s_i=\min(m_i,r_i)\),
\(V=\prod_i s_i\), and define the resident knapsack
\[
 \log W_D(S)=\max\left\{\sum_i x_i\log m_i:
             0\le x_i\le1,\;\sum_i x_i\log s_i\le \log S\right\},
\]
with free \(s_i=1\) axes, and \(W_D(S)=M_D\) for \(S\ge V\).

**Mixed theorem.** Tensor together \(A,D\), and optionally \(P\) disjoint
monomial copies (permutation and diagonal factors can be reindexed and
scaled). The sharp query exponent scales as
\[
 P\begin{cases}
        R_D M_D Q_A/W_D(S), & S\le V,\\
        R_D T_A(S/V), & S\ge V .
   \end{cases}                                                       \tag{2}
\]
Include the floor \(P M_A M_D\) in the total classical word-work exponent.
The two regimes meet at \(S=V\); when either family is empty the corresponding
factor value is one. When the dense factors are square of total dimension
\(D_0\), (2) reads \(P D_0^2 Q_A/S\) below \(D_0\), and
\(P D_0 T_A(S/D_0)\) above it. This is a mixed tensor product, not the
maximum of costs for separate pure kernels. The sharp gate-count statement
for actual matrix multiplication and its smaller matched work interval
are given in §6.

*Examples.* The upper triangular Boolean zeta factor has
\(F_Z(\beta)=1+(2^{1/\beta}-1)^\beta\), because the one-input row's weight is
at most one and the total cap is \(2^{1/\beta}\).
Thus for depth \(k\), workspace \(2^{\sigma k}\), the exact zeta exponent is
\(\sup_\beta[\log(1+(2^{1/\beta}-1)^\beta)-(1-\beta)\sigma]\).
This is equivalently the Hamming-layer form of the subset-zeta curve; near full workspace it is
\(1+[2/(3\sqrt3)]\sqrt{2/\ln2}\,(1-\sigma)^{3/2}
+O((1-\sigma)^2)\) in the fixed-exponent limit.
At \(1.5^k\) space the optimal work base is about \(2.23612\) per depth.
Every invertible 2×2 factor is, up to nonzero diagonal scales and coordinate
permutations, zero-free full spark, one-zero zeta, or monomial. Hence every
mixed invertible binary kernel word is included. A rectangular expanding
example: \(n\) factors each of 3×2 and 9×2 have \(V=4^n\) and a knapsack
breakpoint at \(S=2^n\), since the latter factors buy more output width per
resident rank word. None of these examples assumes an asymptotic MM bound.

## 2. Sparse finite footprint, typed cone cover and dual equality

Write \(K=C^{\otimes k}\), and \(L_k(Y)\) for the corresponding lexicographic
leading set; these are leading basis
elements of the subspace of the row code supported on input words \(Y\).
For a fixed first output index \(i\), let \(Y_i=\{y:i\in L_1(Y_y)\}\), where
\(Y_y\) is the fiber on the first *input* coordinate over the remaining input
word \(y\). If a word \((i,x)\) is a leading row, take a representing
nonzero code vector \(\sum_{a\le i} f_a\otimes g_a\) with \(g_a\) in the suffix
row code, and \(x\) leading in \(g_i\). For any physical suffix \(y\) with
\(g_i(y)\ne0\), its first-axis fiber has leading \(i\) and support in \(Y_y\).
So \(g_i\) is supported on \(Y_i\), which proves the inclusion
\[
               \{x:(i,x)\in L_k(Y)\}\subseteq L_{k-1}(Y_i).
\]
In the rectangular case this is only an inclusion (it does not assert that
all free coefficient functions in the earlier rows lift simultaneously).

For a choice of positive feasible \(\nu\) at \(\beta>0\), put \(p=1/\beta\).
By (F), \(\nu(L_1(Y_y))\le |Y_y|^p\). The inclusion and Minkowski induct:
\[
 \nu^{\otimes k}(L_k(Y))\le \sum_i\nu_i |Y_i|^p
 \le \left(\sum_y\nu(L_1(Y_y))^{1/p}\right)^p\le |Y|^p.        \tag{2}
\]
This numerical inequality uses only finite probabilities/sums and thus no
order or positivity on the field. Exact mixed submatrix ranks enter here:
if a \(t\)-dimensional subspace of the row span of outputs \(E\) is supported
on \(Y\), its own \(t\) distinct Gaussian leading rows belong to
\(L_k(Y)\cap E\). If \(E\) is drawn from output type \(\tau\), all these labels
weigh \(2^{k\langle \tau,\log_2\nu\rangle}\). Thus the support has size
\[
      |Y|\ge \left(t\,2^{k\langle\tau,\log_2\nu\rangle}\right)^\beta.
\]
Use any sequence of exact rational types tending to fixed \(\tau\). If
\(H(\tau)>\sigma\), its \(\Theta(2^{kH(\tau)+o(k)})\) outputs outweigh workspace
exponentially. The standard epoch rank bound (§5, holding
epoch read labels fixed) with \(t\) a constant multiple of workspace gives
\[
  \log_2(\text{reads})/k \ge
   H(\tau)-(1-\beta)\sigma+\langle \tau,z\rangle-o(1),
   \qquad z_i=\beta\log_2\nu_i .                               \tag{3}
\]
Other output types do not impede selection of these epochs. In finite fields
the selected types have exactly the deletion rank profile used by the
§5 adaptive/quantum short-segment proof, including its whole-success
tail. The same asymptotic t applies there (with constants depending on a
fixed alphabet), and the purely linear dependence of the decoder outputs
is unchanged even under nonlinear states on independent input words.

The baseline \(\Omega(r^k)\) for reads uses nonzero columns: over formal
indeterminates each such input must be queried; under uniform finite inputs
a transcript omitting any coordinate has probability at most \(1/q\) of
being wholly correct. In the quantum case use a row combination nonzero
on at least \((1-1/q)r^k\) coordinates (uniform random row combination
achieves that average). The one-output Fourier/coset bound in §5
forces at least half the support to be queried in its worst-case budget
to beat success \(1/q\).

### 2.0 Literal footprint closure and a finite covering theorem

Let C=A⊗B with both factors satisfying (F). Write an input index as (a,y) on a first physical input index a and a suffix physical input index y; Y_y is the first-coordinate fibre. For a first row i put `Y_i={y:i∈L_A(Y_y)}`. A global shortened leading word (i,x) has a witness with outer row coefficients above i zero and whose ith coefficient function has leading suffix x. Where that coefficient suffix function is nonzero at y, the first-factor vector leading i lies in the shortened code on Y_y. Thus `x∈L_B(Y_i)` (this is only inclusion; rectangular earlier functions need not lift).

For a physical first input a put `H_a={y:a∈N_A(L_A(Y_y))}`. Whenever a∈N_A(i), then Y_i⊆H_a. Consequently the suffix leading words that can contribute to the a-fibre of N_C(L_C(Y)) are all among L_B(H_a), by monotonicity. The B condition gives at most |H_a| possible suffix-neighbor inputs. Sum on a:
```
|N_C(L_C(Y))| ≤ Σ_a |H_a| = Σ_y |N_A(L_A(Y_y))| ≤ Σ_y |Y_y| = |Y|.
```
This uses the original physical row neighborhoods, not just numerical powers or a weighted relaxation. It tensorizes for every word of qualifying matrices, including different shapes and finite fields. Equivalent operational statement: any supported coefficient subspace of physical rows E with at least t dimensions gives at least t leading rows in E whose joint literal neighborhood size is at most the support size of that subspace (even though the actual support sets need not contain that neighborhood coordinate by coordinate).

At workspace S (enough counters, constant-factor capacity convention), let
```
F(S) = min Σ_{A⊆[M], 1≤|A|≤S} |N(A)| x_A
       such that x_A≥0, Σ_{A∋i}x_A≥1 for every i.
```
Dual is `max Σ_i z_i` with z_i≥0 and Σ_{i∈A} z_i≤|N(A)| for every |A|≤S. Note F(S)≥R: for every input column a choose a nonzero row i there; the weighted set cover counts a in all sets covering i, with total weight at least 1. Constant changes in S change F(S) by at most constant factor: split classes into subgroups and each new subgroup has no larger neighborhood.

For every matrix satisfying (F), optimal query cost Q(S) for exact formal no-spill decoding obeys
`Ω(F(S)/(1+log M)) ≤ Q(S) ≤ O(F(S)(1+log M))`.
Finite-field arbitrary adaptive/randomized expected and quantum worst-case query lower hold in the standard independent-input/full-word model and normal charged control, with whole-answer success≥2/3. The upper is a nonuniform fixed read program (or offline query-only cover construction), NOT a claim of polynomial-time uniform scheduling or polylog arithmetic work for arbitrary matrices.

Upper: weighted greedy set cover gives a sum of chosen neighborhood sizes ≤H_M F(S). To see it, if n rows remain uncovered, some allowed A has cost per newly covered row ≤F(S)/n by averaging the fractional optimum. Assign a row to the first set that covers it. For one assigned set, keep its ≤S output accumulators and stream each column in N(A) once, with its appropriate coefficients to these outputs. Discard round, continue. A constant division of S leaves indexing room. Arbitrary dense matrices may require Θ(S) arithmetic updates per read in this simple upper; query cost is exactly the claimed quantity.

Lower: take an optimal dual z, delete weights below F/(2M) losing at most half the mass; remaining weights lie in [F/(2M),F], so some dyadic level E has dual mass Ω(F/(1+log M)). Let z_min be its smallest weight (within a factor two of all weights there). If |E|<C S, divide E into O(C) sets of size≤S; their dual weight each ≤R. Without reading everything the full decoder cannot be correct formally, and in finite-field bounded-error models baseline Ω(R) follows from no zero columns and the usual transcript or one-output Fourier combination. So this small-level case is covered by the baseline. Otherwise partition into complete epochs of e=Θ(S) indexed final outputs from E, others harmless (unread). Let J be distinct labels read in an epoch. With 2S fixed formal outputs, the derivative through S entering words forces a subspace of at least S independent combinations supported inside J. Its Gaussian leading labels all belong to E. By (F), take any S of them: their neighborhood cardinality is ≤|J| and their weight ≥S z_min by the dual. Hence each complete epoch costs ≥S z_min reads, and there are Ω(|E|/S) epochs. Their raw query sums give Ω(|E|z_min), i.e. Ω(mass(E)). No assumption that the chosen leading rows use just the actual queried columns; the inequality is cardinal, exactly what's needed.

Strong models: for any e≥e0=Θ(S) selected labels from E, strict deletion fewer than S z_min columns leaves rank>e/2, otherwise e/2 leading labels of a supported kernel include S labels giving the same contradiction. Thus the finite classical decision-tree or quantum additive oracle argument in §5 applies with fixed cheap budget S z_min across all larger e. If budget O(1), the desired level-mass lower is O(M/S)≤O(R), covered by baseline. Whole correctness and charged state are the same as those theorems; no quantum direct-sum premise. If e0 is comparable to |E| use the preceding small-level baseline.

### 2.1 Construction and arithmetic execution

For an output type \(\tau\), choose a joint plan \(p_{A,i}\ge0\), supported on
\(i\in A\ne\varnothing\), with second marginal \(\tau\). Let \(\lambda_A\)
be its first marginal, \(p_A\) the conditional distribution, and
\[
          h=\sum_A\lambda_A H(p_A),\qquad
          b=\sum_A\lambda_A \log_2 n(A).
\]
A cone specifies \(\lambda_A k+O(1)\) axis positions of kind \(A\), and
includes words which choose a symbol in \(A\) at each such position with
the specified conditional integer counts. Align rounding with the exact
row counts by rounding each \(i\) column of the joint plan independently.
The resulting class size is \(2^{hk+o(k)}\) by multinomials. Its input
neighborhood is contained in the rectangular product of the \(N(A)\),
with size \(2^{bk+o(k)}\). Transposing coordinate positions acts transitively
on the entire fixed output type, so a uniformly distributed permutation of
this cone covers any given member with probability class-size/type-size.
A greedy permutation cover has at most \(O(k)\) times the inverse of that
fraction many cones. Assign every output solely to its first covering cone,
then split into batches of at most the availably buffered output count B.
There are at most \(1+\text{class-size}/B\) batches per cone.
Consequently this type's achievable work exponent is
\[
                 H(\tau)+b-\min(h,\sigma).                      \tag{4}
\]

Here is the arithmetic execution, not just a query accounting argument.
Within each batch maintain only that batch's accumulators. Choose a prefix
of free coordinate axes (they need not be adjacent) with the largest input
size product at most B; if not all axes fit, that prefix product exceeds
\(B/r\). Fix one suffix input tuple at a time, read the prefix cube, apply the
restricted tensor decoder along its prefix axes (successive constant-size
matrix actions), and address the one resulting prefix value for each
assigned output. Multiply it by the scalar product of the base suffix
coefficients (zero cases can be skipped). Input and output widths of each
local prefix matrix are respectively \(n(A)\) and \(|A|\le n(A)\) by full
row rank. Thus every intermediate prefix array and the cost per prefix
step are \(O(B)\), and per suffix the cost is bounded by a polynomial times
the prefix product. If the prefix is the whole cone and smaller than B,
the batch size is at most that product, so the same charge applies.
This yields \(\mathrm{poly}(k)\) times reads in decoder arithmetic work.
For an oriented physical MM product count one may instead form each needed
left/right input linear form by a direct streamed sum, then do its one
native product. This keeps space and product count; it **does not** bound
total raw-operand encoding additions by the decoder arithmetic exponent.

Uniformity does not assume an exponential read-only scheduling program:
precompute on blocks of \(\ell=\lfloor\sqrt{k}\rfloor\) axes (and the final
short block), integer joint types, local cone covers, and assigned class
lists; enumerate only desired patterns of fixed-alphabet \(A\)-labels,
not distinct elements of an \(\ell!\) group. The resulting local
preparation is \(2^{O(\ell)}\) time and space, negligible. The desired local
plan is found by enumerating constant-dimensional integer joint counts,
scoring exact products of multinomials, neighborhood sizes and capacity.
Classes for the full input are products of local classes; their cones are
products of local cones, and their capacity product is within B. Choose
local log caps \(\lfloor \ell_i\log_2 B/k\rfloor\) with \(B\) a small fixed
fraction of available workspace. This keeps tables and both batch/prefix
work arrays within budget and changes no exponent. Take \(k\to\infty\),
\(\ell\to\infty\). Uniform type approximation of conditional entropies
follows from finite alphabets and continuity on the compact joint simplex
(including zero columns of the joint plan); the worst-type rate at length
\(\ell\) is bounded by the maximum of the continuum rates plus \(o(1)\).
Independent iteration over local lists makes all indexing polynomial
per buffered accumulator update. Summing over global product types does
not add an extra asymptotic factor: their cost sums multiply the local
cost sums.

### 2.2 Equality and palette extension

The compact plan set at a fixed \(\tau\) is convex, \(b\) linear, \(h\) concave.
The optimum beyond \(H(\tau)\) in (4) is
\[
 \min_{p}\max_{0\le\beta\le1}[b-\beta h-(1-\beta)\sigma]
 =\max_{0\le\beta\le1}\left[-(1-\beta)\sigma+
                            \min_p(b-\beta h)\right].             \tag{5}
\]
The interchange uses the elementary finite-dimensional convex-concave
minimax theorem; the plan and the interval are compact, with continuous
convex/affine function. For fixed \(\beta\), the minimum is the lower
convex envelope over distributions supported on one \(A\), at the
specified marginal \(\tau\). Its supporting hyperplane characterization
gives the supremum of \(\langle\tau,z\rangle\) with
\[
         \langle p_A,z\rangle+\beta H(p_A)\le\log_2 n(A)
                     \quad\text{for every }A,p_A.
\]
Indeed an affine supporting bound can be written linear in probability
vectors; compactness of the hull and separation gives equality, also by
limits at simplex boundary. For \(\beta>0\), the maximum of left side
over \(p_A\) is the Gibbs log-sum \(\beta\log_2\sum_{i\in A}2^{z_i/\beta}\),
so these are precisely the constraints in (1). The \(\beta=0\) value is
the right limit of the dual optimum (equally: the plan cost differs by at
most \(\beta\log_2 m\), uniformly). Thus (3) matches (4) on all types with
\(H(\tau)>\sigma\). Types with \(H(\tau)\le\sigma\) cannot increase the
maximum since choosing \(A=[m]\) with \(p_A=\tau\) gives \(H(\tau)+b-h=\log_2 r\).
If equality only in the limiting type, subexponential changes do not matter;
the same chosen plan establishes that bound. Finally maximize over
\(\tau\); \(H(\tau)+\langle\tau,z\rangle\) maximizes to
\(\log_2\sum_i2^{z_i}\). This proves (1).

The leading-fiber inclusion and weighted Minkowski hold verbatim with
different feasible row weights \(\nu_C\) and one common \(\beta\). Use
weights \(\prod_j \nu_{C_j}(i_j)\) on physical output words. Fix one type
\(\gamma_C\) of physical row labels per factor category \(C\).
All such words have the same weight
\(w=2^{k\sum_C\lambda_C\langle \gamma_C,\log_2\nu_C\rangle+o(k)}\).
If \(t\) distinct leading words of this selected type occur in the
row-space subspace supported on \(Y\), then
\[
                               |Y|\ge (t w)^\beta.               \tag{A1}
\]
The case of one leading word \(I=(i_1,\dots,i_k)\) gives the *exact*
support lower bound \(\prod_j n_{C_j}(\{i_j\})\): take the feasible
\(\nu_C(i)=n_C(\{i\})^{1/\beta}/m_C\) and let \(\beta\downarrow0\) at
fixed \(k\) in (A1). This limit is a numerical statement about a fixed
finite support, not an asymptotic state limit.

For upper cones and duality, apply the conditional-type plan separately
in every category, mix their costs by \(\lambda_C\), and use a single
\(\min(h,\tau)\) for the aggregate output batch capacity. Orbits under
coordinate permutations **within categories** act transitively on the
physical typed rows. The compact minimax argument from the one-seed
proof uses one shared multiplier \(\beta\in[0,1]\) for this same
capacity: the fixed-\(\beta\) minimization separates across categories.
Then each output type optimization is its own Gibbs log-sum. Thus the
uniform cone upper and A-only weighted lower give exactly
\({\cal A}(\tau)\), not a sum of separately chosen optimal \(\beta\)'s.
Uniformity uses consecutive subblocks of size \(\lfloor\sqrt{k}\rfloor\)
within each category and only subexponential-sized local tables. The
sublinear remainder of any zero-proportion category is executed directly.

## 3. Dense rectangular crop ranks and knapsack

For any selected physical output labels O and input labels J, and 0<β≤1,
```
rank K[O,J] ≥ (|J|/R) |O|^β c(β),
c(β) = ∏_i min(1,s_i/m_i^β).
```
Empty sets are trivial. Proof by induction. Write K=A⊗B, A of shape m×r, B input length R_B. Group O by its outer output row and let a_i be its fibre sizes. Order A rows with a_i nondecreasing. Let V be the space of coefficient vectors on O annihilating the cropped physical input J. Filter V by killing its first j−1 A-row coefficient fibres. For inner input label x, let b_x be the number of allowed A columns in J there. At filtration step j, if b_x≥m−j+1, the submatrix of remaining A rows on those b_x columns is injective on its row coefficients by full spark. Thus the inner transform of every remaining coefficient fibre is zero at x. Let G_j={x:b_x≥m−j+1}. The dimension drop for killing the jth coefficient fibre is the dimension of its projected coefficient space, at most a_j−rank B[O_j,G_j]. Their sum is dim V, because all coefficient fibres killed implies the zero vector. So the target rank is at least Σ_j rank B[O_j,G_j]. No independence of the full rows or square shape was used.

By induction the sum is at least `c_B/R_B · Σ_x Σ_{i=1}^{min(b_x,m)} (a_i^↓)^β`, where the inner sum is over the largest sizes. Write a=Σa_i. In the case m≤r, the top min(b,m) summands capture at least the fraction min(b,m)/m of the full sum, and `Σ a_i^β≥a^β`, so this is at least `(b/r)a^β`. In the case m≥r, the top r sum is at least `a^β min(1,r/m^β)`: normalize by a to a sorted simplex point, express it as a convex combination of vectors uniform on first h labels, and use concavity of the top-r sum on that sorted chamber. At a uniform h-prefix the value is `min(r,h)/h^β`, which is at least the stated minimum. For b≤r, the top b sum is at least b/r of the top r sum. Summing x gives |J|/r without losing rate, completing the induction. Proof uses dimensions only and preserves characteristic.

### 3.1 Sharp lower and resident compiler

The fractional one-constraint knapsack dual gives
`log W(S)=min_{0<β≤1} [log S + Σ_i max(0,β log m_i−log s_i)]/β`
when 1≤S≤V. For S≥V use W=M. Indeed usual cost multiplier λ is 1/β≥1, since each nonfree value/cost ratio≥1; include fixed free contributions even when a cost is zero. A minimizer can be taken from the finite set of reciprocals of nonfree ratios (plus 1), with `β≥1/log_2 L` whenever nonfree factors exist. This also follows directly by sorting. If all s_i=1 then V=1 and W=M. Let β be such a minimizing choice. At a half-input crop the rank guarantee reduces to `≥ (1/2) S (e/W(S))^β` for e chosen output labels (if S≥V the baseline suffices).

Fixed formal rational schedules: for `e=ceil(C_L W(S))` output writes per stage, when this is ≤M/2, choose C large enough that with fewer than R/2 distinct reads the unread columns still have rank≥2S. But all dependence of that stage on those coordinates factors through S entrance words, by generic first variation, contradiction. Each complete stage costs Ω(R). This yields Ω(RM/W(S)). If e>M/2 baseline Ω(R) gives the same order: all matrix entries are nonzero and every input influences the output. Writes cost Ω(M) in the arithmetic-machine model. No DAG restriction.

Sort factor ratios log m_i/log s_i (free first), retain complete resident factors up to their product-s bound (use fraction of S as safety margin). Rounding one fractional factor loses at most L in W; replacing S by S/constant loses only a bounded factor since slopes ≤log_2 L. Nonresident output labels are held fixed in each batch. Weight source queries by the product of those fixed nonresident matrix entries. For each resident input label considered below, its effective scalar is a sum over all nonresident input labels of these weighted raw inputs. These sums need not be stored in a global array.

Split retained factors into contracting m_i≤r_i and expanding m_i>r_i. For each resident expansive-input assignment, compute the full transform in the resident contracting factors on the collapsed nonresident-weighted data. Stream a contraction recursively: for every fixed first input column, compute the child contraction, then add it into the current output tensor with the appropriate first-factor coefficients. Each input of the resident contracting transform is requested exactly once across child leaves, its workspace is O(M_C+k) (reorder one-output factors to the tail so nontrivial output prefix sizes decrease geometrically), and its work is poly(k) times input length (since cumulative output dimensions never exceed their input dimensions). Store all contracted tensors, needing M_C R_E=∏resident s_i words. Total raw reads of this step are exactly R for a fixed nonresident output batch, and all address and suffix weight calculations cost poly(k) per read.

Now expand the intermediate in the retained expansive factors. For each contracting-output coordinate, take its stored expansion-input tensor, and enumerate first expansion-output rows depth-first. For a fixed row collapse the first expansion *input* coordinate, forming a smaller suffix input tensor, and recurse. Temporary size O(R_E+k) by putting one-input factors to the tail. Total time poly(k) times output size because r_i≤m_i throughout this expansion, and the final values can be emitted immediately. No transformed outputs are reread. One batch therefore costs poly(k)(R+M_resident) operations and R reads. There are M/M_resident disjoint batches, giving the desired rate, and the whole live storage fits by constant budget slack. Bounded shape alphabet permits uniform fixed ordering of finitely many dimension types (or exact factor capacity products); enumeration and coefficient lookup store O(poly(k)) metadata. This uses a few real arithmetic operations per scalar factor multiplication in the algebraic model; over a fixed finite field bit-work overhead is polynomial in index length. If S≥V a single batch suffices.

## 4. Mixed leading filtration and matching compiler

Choose ANY e distinct physical output labels O from a single sparse output type τ (word frequencies in the m physical basis labels), with arbitrary dense output labels attached. For each sparse row i, let O_i be the chosen dense rows in its fibre and a_i=|O_i|. Let J denote a set of deleted physical input labels, indexed (sparse input y, dense input x), with J_x the sparse support allowed at x. Let U be the coefficient kernel on O of the matrix K cropped to the complement of J. This is a linear space of coefficient arrays; no assumption that the physical output rows are themselves independent (D may expand).

Filter U in descending sparse leading-row order. At i, with higher sparse coefficient fibres zero, the current fibre projection C_i has dimension d_i and is a subspace of coordinates O_i in the dense output coefficient space. For any x, if the dense image of such a coefficient vector has nonzero value at x, its sparse code projection has leading row i and is supported in J_x. Define `H_i={x:i∈L_k(J_x)}`. All those dense images are supported in H_i. Thus
`d_i≤a_i−rank D[O_i, complement H_i]`.
The filter has total dimension sum_i d_i=dim U because killing all coefficient fibres leaves zero. Apply §3’s inequality (constant c_D at beta_D):
```
rank K[O, complement J]
 ≥ c_D(β_D) Σ_i a_i^β_D (1−|H_i|/R_D).                     (a)
```

For feasible positive weights ν_j at a fixed β_A>0 with p_A=1/β_A, every sparse row of type τ has same multiplicative weight w=2^{k⟨τ,log_2 ν⟩}. The leading-fibre rank inequality of §2 says `Σ_{i∈L_k(J_x)} weight(i)≤ |J_x|^p_A`. Minkowski on the sum of column-position indicators, restricting to type τ, proves
```
w Σ_i |H_i|^p_A ≤ |J|^p_A.                              (b)
```
This is uniform in e, O, J. All projection and degree arguments are field-independent.

### 4.1 Below the dense rank capacity

If `|J|< (R_D/2) w^β_A`, then by (b) every H_i has size<R_D/2. Hence (a) is at least `c_D(β_D)e^β_D/2`, since nonnegative β_D≤1 gives Σ a_i^β_D≥e^β_D. Choose β_D dual optimal for W_D(S), so e_0≈C W_D(S) writes force crop rank≥2S on the nonqueried columns if within-stage reads are fewer than the local deletion budget. If e_0 is a nontrivial fraction of total type outputs, the baseline R_D R_A covers rates at saturation. Otherwise multiply |J|-threshold by the stage count M_D × 2^{kH(τ)+o(k)}/e_0.

For explicit sparse weights, `ν_j=n({j})^(1/β_A)/m` is feasible, since n(B)≥n({j}) for j∈B. Then `w^β_A=2^{k(Στ_j log n({j})−β_A log m)}`. Optimize τ and take β_A→0 **after** the fixed-exponent asymptotic. The loss vanishes and Gibbs maximization gives `max_τ[H(τ)+Στ_j log n({j})]=log Σ_j n({j})`. Thus the full low-space query scale follows, including identical dense capacity at S=V. If all row neighborhoods have size one, the sparse overhead is exactly reading its physical-label copies and the same baseline applies.

Upper: process each sparse output independently. It needs n(i) native inputs across the sparse coordinates; each requested dense scalar at x for this output is computed as a direct sum over those n(i) x-fibre values with stored constant coefficients. Run §3’s dense compiler with exactly those input accessors, so raw reads multiply by n(i); adds multiply by only a polynomial times n(i) per dense input. Sum n(i) over all tensor outputs to obtain Q_A. The output work also costs M_A M_D. No attempt to memoize a complete dense input fibre beyond budget.

### 4.2 Above the dense rank capacity

Use β_D=1, c_D(1)=V/M_D. With
`|J| < (R_D/2)(we/(2M_D))^β_A`,
(b) bounds the number of bad fibres |H_i|>R_D/2 by less than e/(2M_D). These account for <e/2 physical output labels because a_i≤M_D. On good fibres (a) gives crop rank≥Ve/(4M_D). Hence e_0≈C S M_D/V eligible output writes suffice, and the number of such epochs is Ω(M_type V/S), where M_type is sparse type population alone. Multiply by read threshold `Ω(R_D(w S/V)^β_A)`. At a type with entropy>log(S/V)/k this is the same dual objective as in the exact frontier in §2, multiplied by R_D. Types with lesser entropy cannot dominate the raw-input baseline R_D R_A by the original upper bound in §2 (choose the whole sparse row set). At scratch ≥V M_A the single-resident pass achieves baseline reads plus output work. Taking S near V exponent merges these statements with the small-space branch, with fixed slack or a one-sided limiting schedule.

Uniform upper: factor D as contracting components (m_i≤r_i) followed by expanding components (m_i>r_i) in tensor address order. Each sparse input access in the uniform linear upper in §2.1 becomes streaming contraction of its entire R_D-sized dense fibre into V intermediate words. The resident tensor coefficient for every sparse intermediate word is this compressed V-vector; perform its linear scalar operations componentwise. On finalization of one sparse output, emit its dense fibre by §3’s depth-first expansion, without exposing outputs as scratch. Streaming contraction costs poly(k_total)R_D per sparse read, componentwise operations cost V≤R_D times original sparse work, and expansion costs poly(k_total)M_D per final sparse output. Total space V times sparse workspace plus O(V+poly(k_total)), which is covered by constant slack. This uses exact linear sparse scheduling, not a purported lifting of arbitrary nonlinear states. Its read and arithmetic exponents match the stated frontier.

### 4.3 Monomial copies and heterogeneous sparse factors

Identity/permutation-diagonal factors amount to P disjoint copies; multiply both claimed read and write counts by P. Lower naturally accommodates interleaved copies: K cropped on any row set O and column set complement J splits as direct sum on the copy decomposition, and (a) sums over all cells (c,i). In (b) apply the same bound inside each copy using J_c and H_ci, then sum \(\sum_c |J_c|^{p_A}≤(\sum_c |J_c|)^{p_A}\). With identical weight w on the chosen sparse type in each copy we get exactly the original bound with the sum over all (c,i). Thus upper/lower on number of bad fibres, and both stage sizes, are unchanged; population is now multiplied by P. This is a global affine-fibre rank inequality, not a naive direct sum for quantum superposition queries. Upper treats copies sequentially. Permutations and invertible coordinate scalings only relabel/rescale answers; additive query costs are unchanged by label-dependent response conjugation.

For a fixed finite palette of sparse factors C_a obeying their own condition (F), use per-axis feasible ν_j, common β_A, and conditional physical output types τ_a within the positions of palette symbol a. Weighted fibre induction in §2 holds replacing a repeated ν by the ordered product measure; within a conditional type the weight is exactly the product of those per-symbol weights. Counts by type and neighborhood sums multiply across distinct positions of the palette. Thus (a)–(b) and their use are identical with H as weighted conditional entropy and \(k\langle 	au,z
angle\) as the sum of the symbol-specific type contributions. Low-space Q_A is the product over all sparse axes of their singleton neighborhood sums. At high space use the already matching finite-palette middle formula evaluated at scratch S/V (uniform cone batching may reorder axes or use local palette-conditional counts). This absorbs the monomial, square, and finite sparse palette aspects without requiring same orientations or a common square shape on the dense side.

## 5. Strong lower models on independent input words

### 5.1 Classical continuation through the entering state

Let a selected physical output family have population \(M_0\). The rank
arguments above furnish \(e_0\) much smaller than \(M_0\) in any regime
improving the baseline, and a deletion budget \(d\), so every \(e_0\) distinct
chosen rows retain rank at least \(2S+1\) if fewer than \(d\) input coordinates
are deleted. Constant increases in \(e_0\) ensure this, by the rank profiles.
In a fixed formal run, freeze the inputs received during one epoch of
\(e_0\) writes. Dependence on the rest factors through the entering \(S\)
words. First variation gives a rank-\(\le S\) factorization of the unread
columns, at a generic rational point, contradicting cheapness. Sum over
completed epochs of eligible outputs; interleaved other outputs are
write-only and do not enter the argument.

Over a fixed finite field \(q\), treat \(S\) as at least the bit-size of
usable state divided by \(\log_2 q\), round up, and fix any possible entry
state for the epoch. Run its continuation decision tree on unrestricted
uniform input, not conditioned on reaching that state. Its leaves fix the
queried coordinates and their values, and the proposed labeled predictions.
Under a cheap leaf, the unread coordinates are subject to affine equations
of rank \(\ge 2S+1\) for the answers to be right. Distinct leaf cylinders
are disjoint even with repetition, variable lengths, and adaptive labels.
The whole-success probability on cheap actual epochs is thus at most
\(q^S q^{-(2S+1)}\); reaching the chosen state only restricts the cylinder
event. Randomness is fixed and then averaged. Constant whole-success
probability implies expected query charge \(\Omega(d)\) per epoch, and
\(\Omega(d M_0/e_0)\) overall. If a family has no improving type, the
nonzero-column baseline applies: a whole-output decision tree leaf
omitting an input has correctness at most \(1/q\) in its cylinder.

### 5.2 Quantum affine-fibre bound with dependent output labels allowed

Write an additive word query \(|i,b\rangle\mapsto|i,b+x_i\rangle\) in the
response Fourier basis. One query shifts each branch's frequency by at
most one coordinate. By induction the input dependence of any terminal
amplitude after \(t\) queries from an input-independent state has Fourier
support in the Hamming ball \(B_t\). Intermediate adaptive control and
measurements can be purified to verify this, retaining private analysis
records that the actual machine cannot reread. An allowed unused query
can be padded with response character zero.

Fix an outcome with its first \(e\) qualifying labelled predictions.
Let \(g\) be the actual rank of those \(e\) selected rows, even when
\(g<e\). If its predicted output fibre is empty there is no success.
Otherwise its affine fibre indicator, in the Fourier basis, decomposes
into cosets of the actual row space. Expanding it by characters on the
\(g\) independent forms shows that on each coset, after restriction to
\(B_t\), the block is a phase outer product divided by \(q^g\);
its norm is the size of the coset-ball intersection divided by \(q^g\).
Sum the corresponding outcome norm bounds, so selection of the output
labels incurs no union bound.

Suppose deleting fewer than \(d\) columns leaves rank at least \(h_e\)
on any such \(e\) rows. Greedily pack disjoint independent blocks of
\(h_e\) columns until their union reaches \(d\). At every earlier deletion
another block exists. Projecting the actual row space to each such block
is surjective. A frequency of weight at most \(t\le d/32\) has projected
weight at most \(h_e/16\) in at least half the blocks, by disjointness.
On any given coset, any particular block has \(q^{g-h_e}\) preimages per
projected vector. The number of projected low-weight vectors is at most
\[
  \sum_{j\le h_e/16}\binom{h_e}{j}(q-1)^j
  \le q^{h_e/16}8^{h_e/16}(9/8)^{h_e}
  \le q^{h_e/2}.
\]
Thus double counting good blocks bounds the input-independent segment
success by \(2q^{-h_e/2}\). In particular \(g\) cancels; no independence
of all the nominated outputs is assumed.

For the entering state in the actual algorithm, count all usable control
and quantum registers of total dimension at most \(2^s\). Pointwise in the
input, its state is dominated by \(2^s\) times the maximally mixed entrance
state. Use \(t=\lfloor d/32\rfloor\) (constant-size cases treated by the
baseline). The rank profiles in §4 give \(h_e\gtrsim S(e/e_0)^\eta\) for
\(e\ge e_0\), with linear growth in the high-space branch and
\(\eta=\beta_D\) bounded below by the bounded-shape factor alphabet in the
low-space branch. Enlarge the constant in \(e_0\) to absorb the entrance
loss. Integrating the dyadic tail \(2^{s+1}q^{-h_e/2}\) bounds expected
qualifying outputs per segment **times the indicator of whole-run success**
by \(O(e_0)\). Sum over segments to obtain \(\Omega(d M_0/e_0)\) queries,
as before, without assuming independent expanding outputs or a quantum
direct sum across monomial copies. In the baseline regime, a random
row combination is nonzero on average on \((1-1/q)\) of the physical input
coordinates, because every column is nonzero. A one-output reduction
may freely retain the emitted results for this query-only argument.
Below half that support, a Fourier coset of the resulting one-dimensional
row space meets the ball in at most one point. This yields success at most
\(1/q\), proving the baseline \(\Omega(R)\) input-query count.

## 6. Strassen: fixed native multiplication complexity and total raw arithmetic

Use the seven standard signed products and trace-coordinate output order
\(C_{11},C_{21},C_{12},C_{22}\). Use the physical leading order
\(C_{11},C_{22},C_{21},C_{12}\). The independent standard-library verifier
*verify_strassen.py* evaluates all 329 nonempty square minors of
the 4×7 integer decoder: 186 zero, 143 of absolute value 1. Thus every
rank used is the same in all characteristics. It checks all 128 source
subsets against (F): slack histograms at 0,1,2,3 are 23,37,48,20, respectively.
The uniform all-field statement is exact, with no modular extrapolation.

For \(q=1/\beta\), a symmetric maximizer has \(\nu=(x,y,y,x)\) by averaging
swaps (the constraints and concave power objective are invariant). The
constraints reduce to \(x\le4^q,y\le2^q,x+y\le5^q,x+2y\le6^q,
2x+2y\le7^q\); omitted same-kind constraints are redundant.
Set \(q_0=\log_{7/2}4\), and \(q_c>1\) the unique solution of
\((4/7)^{q_c}+(2/7)^{q_c}=1/2\). Then the maximizer of the unlogged
objective is
\[
 F(q)=
 \begin{cases}
  7\,4^{1-1/q},&1\le q\le q_0,\\
  4+2(7^q/2-2^q)^{1/q},&q_0\le q\le q_c,\\
  12,&q\ge q_c .
 \end{cases}
\]
To see this first ignore \(x+y\le5^q,x+2y\le6^q\). If the common sum cap
can be saturated, concavity follows by taking the closest-to-equal split
allowed by individual caps; if it cannot, take both individual caps.
These choices obey the omitted conditions: for \(1\le q\le3/2\),
\(7^q/2\le5^q\), and \((7/6)^q/2+(1/3)^q\le1\) by convexity and the
values at the two endpoints. For \(q\ge3/2\), the individual caps suffice
for both omitted inequalities by monotonicity of the ratios of bases
below one, checked at \(3/2\). The cut \(q_c\in(3/2,2)\) is strictly
beyond \(q_0\). This proves the displayed formula without relying on a
floating optimizer. Substitution of \(F(q)\) into (1) is just one real
variable on the compact interval \([q_0,q_c]\) for \(0<\sigma<2\): the
two exterior pieces attain their best values at the adjoining endpoints.
For illustration, at \(2^k\) workspace it gives about \(8.99037^k\) native
products, worse than ordinary cubic *outside this native model*. At
\(2^{1.5k}\) it gives about \(7.78172^k\); at \(2^{1.9k}\) about \(7.08361^k\).
At \(2^{2k}\) the exponent endpoint is \(7^k\). Numerical illustrations
are not needed for the equality or used to claim a speed result.

### 6.1 Intrinsic labels in a fixed bilinear span

Let \(L\subset A\otimes B\) be a linear subspace over a field. Suppose over
its algebraic closure its rank-one locus is contained in the finite union
of paired spaces \(U_i\otimes V_i\subseteq L\), with each \(U_i,V_i\) linear
and both nonzero. Regroup \(L^{\otimes k}\subset
A^{\otimes k}\otimes B^{\otimes k}\) between the two long legs. Every
nonzero rank-one point \(a\otimes b\) in this regrouped space belongs to
one of the paired spaces
\[
  \left(\bigotimes_{j=1}^k U_{i_j}\right)
   \otimes
  \left(\bigotimes_{j=1}^k V_{i_j}\right).
\]
Proof: for each \(j\), let \(U'_j\subseteq A\) be the image obtained by
all contractions of \(a\) along the complementary \(k-1\) axes, and
likewise \(V'_j\). Choose the two contraction functionals independently.
The resulting dyad is in \(L\) since contracting any expandable tensor
in \(L^{\otimes k}\) along the other pairs has image in \(L\).
Thus the irreducible nonempty projective Segre
\(\mathbf P U'_j\times\mathbf P V'_j\) is contained in the finite union
of the closed paired Segres, hence lies wholly in one of them. Therefore
\(U'_j\subseteq U_{i_j}\) and \(V'_j\subseteq V_{i_j}\). The intersection
of the resulting \(k\) independent mode-space constraints is exactly
\(\bigotimes_j U_{i_j}\) on \(a\) and its analogous space on \(b\);
this is immediate by choosing a basis adapted to the specified space
in each factor. The converse follows by tensoring. Over finite fields
take the algebraic closure at the start; the resulting linear-space
membership descends when the advertised pairs are defined over the
base field. In the applications below they are. In particular any finite
list of distinct rank-one rays becomes exactly the Cartesian power of
that list, even though candidate left and right factors were allowed
to be entangled across all levels.

For the seven standard signed Strassen atoms \((a_i,b_i,c_i)\), the
\(36\times21\) second-compound column matrix
\[
 W_{\bullet,(i,j)}=(a_i\wedge a_j)\otimes (b_i\wedge b_j),\qquad i<j,
\]
has the following zero-based row indices of a determinant \(+1\)
minor (lex order for the two pairs of exterior coordinates):
**1,2,3,4,5,6,8,10,12,13,14,15,16,19,20,21,25,30,31,32,34**.
The same rows and determinant work in both cyclic counterparts. The
portable verifier uses signed exact Bareiss elimination, and replays
the 64 original ordered coefficients as well. If a linear combination
of the seven dyads has rank at most one, the second compound expresses
all its minors as \(W(\lambda_i\lambda_j)_{i<j}\), so all pairwise
products vanish; at most one coefficient is nonzero. This also proves
linear independence of the seven dyads by applying it to zero. No
characteristic is excluded. F already verified the base point census
by exact Gröbner charts over characteristic zero and literal F2
enumeration in *the prior base-case computational note*;
the small unimodular minor provides a direct uniform proof, not a claim
of a new Strassen classification. The second-compound criterion is
standard; see [Domanov–De Lathauwer, Part I](https://arxiv.org/abs/1301.4602).

Suppose an exact oriented bilinear schedule computes \(A B\) using
arbitrarily synthesized left linear forms on the actual \(A\), right
linear forms on the actual \(B\), and linear additions/scales. It can
read the raw input repeatedly. It writes each final output once to a
write-only stream. Assume every nontrivial charged multiplication's
dyad lies in the prescribed native dyad span \(L^{\otimes k}\).
No restriction on individual leaf labels, input encoders, output order,
or change of basis is imposed separately. Then in Strassen (every
field), §§6.1 and the unimodular compound certificate force each such
multiplication to be a known label up to nonzero scaling. A product
of already known raw A and B forms still counts as a charge.

The degree \((1,1)\) part of each state word and output is unchanged
if raw one-input forms are removed from the abstract schedule after
encoding each such multiplication as its native label: they have
zero mixed coefficient. Native dyads are independent, so coefficient
equality of \(AB\) forces the exact native decoder matrix acting on the
abstract independent labels. The number of state words does not
increase under this projection. Thus all of the **linear** native
decoder workspace/recomputation lower bounds transfer, even though the
physical product values are never independent as random variables:
what is independent is their coefficient tensors. No such inference is made for nonlinear or quantum access to the actual operands.

### 6.2 Matching raw work interval for the standard gauge

Depth k of the ordinary fixed Strassen formula on n=2^k rows/columns,
natural four raw quadrant labels and seven product labels. Raw A,B are
immutable; arbitrary repeated raw reads are allowed, outputs are emitted
once and unreadable, no spill, S=2^(σk+o(k)) writable words. All
multiplications combining A and B are oriented and in the linear span of
the prescribed native dyads for the **entire** depth; see §6.1. Ignore the fixed scalar +/− coefficients as unit
add/sub, not data multiplications. For any field and any fixed σ in
[σ*,2], the minimum total raw arithmetic/work exponent is EXACTLY
the native decoder/read exponent E_Strassen(σ) from (1) specialized in §6.
The lower is that theorem's existing multiplication bound; this note
supplies only its missing way to account for all raw linear work.

In particular σ≥1 (linear-size scratch in the physical matrix side n)
is covered. For the refined threshold set β_c in the opening of §6 and
```
 π = 1−2(2/7)^(1/β_c),              h = 1+H(π),
 a_H=log2(7/4), a_L=log2(3/2), a_F=log2(12/7),
 c=a_F−π a_H−(1−π) a_L,           r=(log2 3)/2,
 σ* = log2(5/3)/(r−c/h) = 0.944783272996… .
```
All exponents are limits with arbitrary positive slack; no claim about
a small constant exact register budget when setting S=2^(σk) literally.

A base output subset has its prescribed native neighbor set T. the opening of §6
already shows that keeping only singleton constraints and the all-four
constraint in the entropy dual has the same maximized value for every
β (the omitted inequalities are obeyed by the symmetric optimum).
Apply the *upper* half of the finite convex dual in §2.2 with only those allowed
cone types. The same worst-type sharp exponent follows, not merely an
optimum for a special type. No other cone types are needed here.

Independently tabulated from the physical F0 factors, for these types the
three quantities (q,d,s) are the same in A and B:
```
                        q=|T|    d=raw labels in union    s=sum_t raw nnz
 high row 11 or 22        4                3                       7
 low row 12 or 21         2                2                       3
 full four outputs        7                4                      12
```
They are counts of *raw form* support, not counts in the decoder.
q≥d≥number of output labels in each allowed type, over every field:
coefficients are nonzero ±1 and source coordinate labels distinct.

Consider a rectangular cone and one assigned batch of its outputs as in
the uniform construction in §2.1. Choose any set P of physical axis positions
(the resident prefix) with d_P=∏_{i∈P}d_i at most a small constant
fraction of S. Write Q for the other positions, q_P=∏_{i∈P}q_i and
q_Q=∏_{i∈Q}q_i. Keep the assigned output accumulators with the same
constant slack as E. For each fixed suffix native term tuple
t_Q∈∏_{i∈Q}T_i do three steps:

1. Form the left and right **raw prefix** arrays, each of size d_P,
   summing directly over the nonzero raw coordinate support of its
   suffix form. Left coordinate a_P uses the original A word labelled
   (a_P,a_Q) in the corresponding raw slots, coefficient the product
   of its prescribed suffix coefficients; right homogeneous analogously.
   There is no materialized transform in slow memory. Across all
   t_Q the raw reads and arithmetic, counting both legs, are at most
   poly(k) times
                          d_P · ∏_{i∈Q} s_i .                (A)
   This is an actual sum of support products, not a maximum per label
   or an assumption of common raw supports. Cost of enumerating each
   support and evaluating its signs is polynomial per word.
2. On these retained raw prefix arrays, use the restricted native
   tensor formula, depth-first. For a first resident axis evaluate
   one q_i child at a time: form its two typed raw *child* arrays and
   recurse, then scatter its already decoded prefix-child result into
   the current prefix accumulator using the local decoder. Only one
   child is active and every typed dimension shrinks by d_i≥2. The
   output size product is at most d_P by the table; sizes of left,
   right, child scratch and decoder arrays sum geometrically to
   O(d_P) words with an absolute constant. Work is poly(k) q_P and
   exactly q_P ordered native products, counting all prefix labels
   even if the assigned output subset is smaller. Crucially we NEVER
   retain the q_P product bank. The raw matrices remain unchanged.
3. For each output (u_P,v_Q) assigned to this batch, add the prefix
   entry u_P times the suffix decoder coefficient at (v_Q,t_Q) into
   that output's writable accumulator. After the last suffix emit
   each complete indexed output once. This accesses no stored earlier
   output. Choose P maximal in d-budget after the requested selection:
   either d_P is within a factor 4 of the chosen cap (hence q_P
   can charge the assigned scratch-many updates per suffix), or all
   axes fit, and the number of cone outputs is then ≤d_P≤q_P.
   Thus work in steps 2–3 is poly(k) q_P q_Q. Extending P is harmless
   for (A)/q_Pq_Q since each added d_i/s_i≤1.

For complete tensor labels step 2 multiplies the exact raw A form by
the exact raw B form (linear maps on disjoint positions commute).
Steps 2 and 3 expand precisely the native decoder coefficients for
the assigned output words. If entries lie in an associative ring the
native identity even respects the product order; the all-field lower
scope still refers to fields as in E. Field scalars ±1 are central.
No new nonnative product is used. Physical permutation of prefix vs
suffix axes reindexes arrays only, not the native prescription.

Type-optimal schedules are uniform by the block products of local
cone lists. The raw compiler does a global pass over each chosen
cone description, with O(poly(k)) indices/counts, before executing it.
Let λ_t be the frequency of each of the three cone types. Selecting
a fraction per type and rounding entails O(1) indices; if enforcing
the strict register constant requires removing a bounded number more,
this changes (A) by only a constant factor. The mandatory shape
state (counters and small factors) is subexponential and the local
cover tables use the same subexponential state as E. No new scheduling
table of root size depends on the raw input.

Logarithms per tensor depth. Relative to the desired native charge,
(A) has exponent surcharge
          a=Σ_t λ_t log2(s_t/q_t) − Σ_{i∈P} log2(s_i/d_i)/k .
Choose fraction log2(s_t/q_t)/log2(s_t/d_t) of each type in P.
It nulls a. The corresponding workspace contribution per axis is
a_t log_2(d_t)/log_2(s_t/d_t). By the table its maximum is the
high singleton value
          σ_0=log2(3) log2(7/4)/log2(7/3)∈(1.046,1.047).
The low value is 1 and full value is 2 log2(12/7)/log2(3)<1.
Thus raw word work matches the native quantity for every cone at
σ≥σ_0. More generally, below σ_0 we can remove resident axes of
total log capacity at most (σ_0−σ)k+O(1) from that exact selection:
for each axis the saved-work/capacity ratio log(s_t/d_t)/log(d_t)
is <0.8. Consequently any above-style cone pays raw surcharge
at most 0.8(σ_0−σ)+o(1) when σ≤σ_0.

This argument proves σ∈[σ*,σ_0], with β=β_c and
π=1−2(2/7)^(1/β), h=1+H(π). Let θ be the fraction of high rows
in the desired output type (not the cardinality of high neighbors).
For the symmetric within-kind type choose full-cone fraction
   λ=min(σ/h, θ/π, (1−θ)/(1−π)).
The full conditional distribution has high mass π, balanced across
the two high and the two low rows internally. Other axes are
singletons, with high mass θ−λπ and low mass 1−θ−λ(1−π).
All full/singleton plans above saturate their β support inequalities:
the associated log weights z_H=2,z_L=1, and ∑_i 2^(z_i/β)=7^(1/β).
Their native exponent is
   N(θ)=2+H(θ)+θ−(1−β) λ h,                               (B)
since λ h≤σ. The global known lower is at least
   E_c=log2(12)−(1−β)σ
(use β=β_c in (1); no need to assume it is the maximizer).
For a non-symmetric type with the same θ, use its own within-kind
probabilities in the full conditional and in the singletons. Its
b=Σ λ log q is unchanged and its h and H(τ) both decrease. The
decrease of H(τ)−h equals the entropy loss of the remaining
nonnegative singleton masses in each kind; hence its native exponent
is no larger than (B). This just uses the entropy chain rule.
The raw cost of the same prefix uses only kind frequencies and
is unaffected by the split within either kind. Round conditional
counts with the exact row type, as in §2.1.

**Unclipped types** λ=σ/h. Choose the resident axes only from the
full-cone kind to fill scratch up to bounded log rounding loss.
There are enough since their log-capacity is 2λ≥σ. The extra raw
surcharge is the positive part of
   a_L + (a_H−a_L)θ + (c/h)σ − rσ .
Meanwhile (B)−E_c=−D_2(Ber(θ)||Ber(2/3)). The Gibbs entropy identity
gives
   sup_θ [(a_H−a_L)θ−D_2(θ||2/3)]
         = log2(1/3+(2/3)2^(a_H−a_L)) = log2(10/9).
Combining this with a_L=log2(3/2), the maximal excess (if surcharge
is positive) is at most log2(5/3)−(r−c/h)σ≤0. If surcharge is
negative, (B) alone suffices. This is the exact derivation of σ*.

**Low-clipped types** λ=θ/π. Now θ≤σπ/h<0.456 and (B) is
2+H(θ)+(1−u)θ for u=(1−β)h/π<1. Hence it increases to the
unclipped boundary, whose native gap below E_c is
D_2(Ber(σπ/h)||Ber(2/3))>0.12 (Pinsker, or elementary binary
convexity with second derivative ≥4/ln 2). The possible additional
raw surcharge ≤0.8(1.047−σ)≤0.083 is smaller.

**High-clipped types** λ=(1−θ)/(1−π). Now (B)=2−v+H(θ)+(1+v)θ
with v=(1−β)h/(1−π)>3. Its global maximum over θ∈[0,1] is
3+log2(1+2^(−1−v))<3.0875. Even adding the raw surcharge
0.8(1.047−σ) stays below E_c≥3.5849−0.42σ throughout σ≥0.944,
since (3.0875+0.8·1.047−3.5849)<0.38·0.944.
This verifies every type. Constants can be checked with rational
enclosures (β∈(.58,.59), π∈(.759,.77), h∈(1.77,1.80),
σ_0∈(1.046,1.047), σ*∈(.944,.945)); no floating sample is used
for sharp interval endpoints. Total across product-block covers
may multiply only subexponential factors as in §2.1. Hence the
raw work is at most E_c in the refined interval, in particular at
most the known native lower E_Strassen as required.

### 6.3 Mandatory limitation: a different physical gauge has a better upper bound

This counterexample limits the preceding theorem; it is not a rank improvement. Both gauges have the same seven exact
scalar products at base size, live over every field, and have intrinsic
rank-one native spans as in §6.1.

For the standard Strassen output matrices \(W\) in trace coordinates, apply
\[
  W\longmapsto U W V,\quad U=I_2,\qquad
  V=\begin{pmatrix}0&-1\\1&1\end{pmatrix}.
\]
Compensating cyclic coefficient actions are \(A\mapsto V^{-1}A\),
\(B\mapsto BU^{-1}\). This is an integral physical isotopy (all inverses are
integer matrices of determinant 1); direct replay of all 64 ordered
coefficients of the transformed seed is included in the verification. The output
decoder of the alternative is the 4×7 matrix reproduced by the accompanying verifier. On workspace
\(2^{1.5k+o(k)}\), the type-cone constructive upper alone is strictly below
\(2^{2.94k+o(k)}\) native products. For standard Strassen the proven decoder
lower is strictly above \(2^{2.95k-o(k)}\) at that workspace. Thus the
standard exact frontier is **not gauge-uniform**. This compares native
product count only; no alternative lower or raw-input arithmetic claim.

The alternative *upper* still uses the dual expression (1), because the
upper construction and its entropy duality require no (F). Criterion (F)
is needed to identify the matching lower, and fails here at all 24 row orders
(characteristic zero); we do not use it to obtain a lower for this gauge.
For any fixed \(\beta>0\), the upper objective is
\(L(\beta)=\log_2\max_\nu \sum_i\nu_i^\beta\) under the 15 neighborhood
constraints. The function \(L\) is nonincreasing: by the upper-side
duality it is a maximum over row types of
\(H(\tau)+\min_{p:\operatorname{marg}p=\tau}(b-\beta h)\); every expression
under the min is nonincreasing since \(h\ge0\). Thus on an interval
\([\beta,\beta+1/200]\), the objective
\(L(t)-(1-t)1.5\) is at most \(L(\beta)-(1-\beta-1/200)1.5\).
For \(t\le0.11\) the singleton cap implies \(L(t)\le\log_2 14\), enough.

At the remaining 178 grid points, the rational tangent data give positive
\(x_i\) and nonnegative \(l_E\) with
\(\sum_{E\ni i}l_E\ge\beta x_i^{\beta-1}\).
Concavity yields the certified unlogged upper
\[
   \sum_i \nu_i^\beta\le
   (1-\beta)\sum_i x_i^\beta+\sum_E l_E n(E)^{1/\beta}.
\]
The replay uses rigorous rational intervals for every inequality and
\(2.94\) as an exact decimal threshold. The largest enclosing numerical
illustration is 2.938245. No numerical optimizer conclusion is read by
the verifier: the optimizer was only used to find the stored rational data.
For standard Strassen use \(\beta=7/12\) with singleton weights
\(4^{12/7},2^{12/7},2^{12/7},4^{12/7}\), feasible by the 15 constraints;
the log lower is \(\log_2 12-5/8>2.95\), verified by the same replay.

The included rational-data verifier *verify_strassen.py* reproduces these bounds
using exact rational powers rather than interval libraries.
The leading-order upper values estimate a real circuit family via the
constructive cone proof, not an optimizer's unattained catalogue price.
This still leaves the best physical gauge and the raw-encoding tradeoff
open. 

## 7. Relationship to strongest matched primary precedents

**A same-model unrestricted control.** The standard native exact frontier
is not a fastest raw-input matrix multiplication bound at these workspaces.
For \(n=2^k\) and fixed \(0<\sigma<2\), split each matrix index into blocks of
side \(b\asymp n^{\sigma/2}\) (use a nearby power of two and constant slack).
Hold one output block, iterate inner block pairs, compute each small product
by resident ordinary Strassen, accumulate, then emit that final block
and never read it again. The workspace is \(O(b^2)\); all operands may
remain read-only. Work is \(\widetilde O(n^3 b^{\log_27-3})\). Thus at the
same workspace the unrestricted exponent is at most
\(\log_27+(1-\beta_0)(2-\sigma)\),
\(\beta_0=(\log_27-1)/2\). This is exactly the value of the standard
native decoder dual at \(\beta_0\). Its logarithmic objective before the
scratch term has derivative \(-2\) there from both sides: the two weights
meet at equality and the derivative of their equal-power sum depends
only on the derivative of their total. At \(\sigma<2\), slightly
decreasing \(\beta\) therefore strictly raises the native lower bound.
In this exact sense a simple control **already beats the standard native
frontier in every fixed subquadratic regime** by leaving its prescribed
dyad span. The manuscript claims a structural theorem about native
decoder work, not an unrestricted speed record.

For closely related storage models,
[Memory efficient scheduling of Strassen–Winograd](https://arxiv.org/abs/0707.2347)
and [Fast in-place accumulation](https://arxiv.org/abs/2307.12712)
study how to reduce auxiliary storage, in particular permitting mutable
inputs and/or use of the retained output as a live accumulation object
in their corresponding algorithms. Their I/O/retained-output successes
do not assert the present write-once arbitrary-linear-decoder frontier.
Our own elementary block control above *does* satisfy the strict
read-only-input/write-only-output model, and is the fair comparison
when discussing raw MM rather than the specified native span.


Ballard–Demmel–Holtz–Schwartz, JACM 2012 (arXiv:1109.1693), bound data
movement through a prescribed computation graph (including Strassen's
decoding graph). [Bilardi–De Stefani](https://arxiv.org/abs/1605.02224)
allow recomputation and tightly analyze I/O of the Strassen CDAG with
a writable second-level store, not minimum number of native products
with write-only output and arbitrary decoder encodings. Related
[alternative-basis pebbling algorithms](https://doi.org/10.1137/22M1502719)
optimize communication under different bases and spill assumptions.
The epoch/query mechanism has [Beame–Kornerup–Whitmeyer](https://arxiv.org/abs/2401.05321)
as close general precedent; the new ingredient here is mixed deletion
rank giving the same numerical entropy optimization as the upper for
one fixed seed. The [exact subset-zeta work–workspace frontier](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/83de9b937b400562bc64e85e14e11349493f93c7/research-archive/subset-zeta-workspace/PAPER.md) gives the Hamming-layer formulation for that special case, with the same classical and quantum scopes. This theorem abstracts the
type construction beyond Boolean zeta and gives the first **measured
application in this file** to Strassen's native decoder. No global
priority claim based merely on these checked sources.

Pure square crop bounds for Fourier matrices and structured Kronecker rank-deficient patterns have substantial prior art, e.g. Delvaux–Van Barel [LAA 426 (2007)](https://doi.org/10.1016/j.laa.2007.05.009). The square full-spark/zeta case is subsumed by the rectangular mixture theorem. BKW [SICOMP](https://doi.org/10.1137/24M1710164) gives powerful quantum matrix-vector slicing and Fourier lower bounds; small-stage coset norm is known abelian oracle classification. The proposed structural addition is the nonlinear arbitrary-aspect crop profile, exact knapsack dual, and matching uniform two-orientation schedule. Search bounded; no absolute priority. This is not a no-spill lower for arbitrary products on raw matrix operands, for writable spill, or for output-dependent roundoff timing.
