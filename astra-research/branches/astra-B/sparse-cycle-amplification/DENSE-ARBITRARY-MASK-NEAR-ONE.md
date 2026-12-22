# Arbitrary prescribed sufficiently dense masks: near-one ordered products

**Theorem (analytic; fresh audit requested).** Put
\(c_0=\log_2(4/3)=0.4150374\ldots\). Fix \(\epsilon,\beta\ge0\)
with
\[
           4\beta+(1+c_0)\epsilon<c_0.
\]
Let \(G\subseteq [N]\times[N]\) be **any prescribed output mask**
with \(E=|G|\ge N^{2-\epsilon}\), and \(1\le w\le N^\beta\)
an integer. There is a deterministic nonuniform signed-ternary
circuit, over every associative unital data ring, computing
exactly its E width-w dot products with
\[
                           E(1+O_{\epsilon,\beta}(N^{-\eta}))
\]
ordered data products for some fixed \(\eta>0\) and all sufficiently
large N. In particular \(\epsilon=1/8,\ \beta=1/20\) is admissible.
E is itself a product lower bound by field output flattening.
No claim of such a bound on total operations or setup, and no
assumption on omitted outputs of the full product. The sparser
physical affine mask, \(\epsilon=1/2\), lies **outside** this
theorem and still uses the separate RR construction.

The transfer into *arbitrary* masks does not use a graph-specific
low rank model or assume a random mask. The private/known-bank
property of the dense reference is crucial, in contrast to using
an arbitrary optimal dense matrix multiplication algorithm.

## 1. Dense reference with separate private and literal bank costs

Let \(B=2^L\), label each dense side by \(\mathbb F_2^L\);
use a binary linear code \(C\le\mathbb F_2^L\) of even
dimension d. Choose it by independent random generator columns
and conditional expectation so that
\[
 \Psi:=\sum_{0\ne c\in C}2^{-\mathrm{wt}(c)}
       \le (2^d-1)(3/4)^L .
\]
More precisely average the sum over nonzero message vectors;
the strict final bound <1 rules out a nonzero kernel word.
For a row–column difference \(t=x+y\), call t good if
\(c\mapsto t\mathbin{\&}c\) is injective on C. The fraction
of bad t is ≤Ψ by a union bound over the nonzero c, because
\(t\mathbin{\&}c=0\) has probability \(2^{-\mathrm{wt}(c)}\).
Treat every edge of a bad difference by a direct singleton
formula, costing at most \(B^2w\Psi\) extra **private**
products.

For a good difference t, partition rows into cosets of
\(t\mathbin{\&}C\); match x to \(x+t\). These full matchings
have size \(k=2^d\), a square, and each required edge belongs
to exactly one matching or a bad singleton. On the full
matchings use the signed RS tape with \(k+(w-1)\sqrt{k}\)
products per matching, valid \(w\le\sqrt{k}+1\), and a
literal cross-pair product bank. Explicitly one may index the
k members by affine words \((i,j)\in F_{\sqrt{k}}^2\), use
\(w-1\) distinct RS axes with shared bucket products, and one
private product per member (the last lane is given opposite
sign on its B factor). Subtracting the private corrected
product from the sum of its corrected shared buckets keeps
each diagonal lane once: other members agree on at most
one axis, while the target member belongs to all its own
axis buckets. Crossing corrections use literal ordered
lane monomials from distinct members. This is the same
audited C892 tape, and it has no auxiliary-field constants
on the data.

A cross from x at one member to the column of another
has difference \(t\mathbin{\&}(1+c)\) for some nonzero
relative codeword c. Thus its difference has zeros on
\(\mathrm{supp}(c)\), and for this relative c there are
at most \(B^2 2^{-\mathrm{wt}(c)}\) physical pairs. All needed
lanes of all crosses are covered by a bank of at most
\(B^2 w^2\Psi\) ordered products. Since the keys are literal
lane monomials, their use at distinct matchings is consistent.

For any \(n\), tile a padded square of side
\(n'=\lceil n/B\rceil B\) with equal dense B tiles using
independent copies of this scheme. Use
\(B=2^{\lfloor\gamma\log_2 n\rfloor}\), \(0<\gamma<1\),
so \(n'/n=1+O(n^{\gamma-1})\). Global private and bank
counts are bounded by
\[
 P/(n'^2)\le1+(w-1)/\sqrt{k}+w\Psi,\qquad
 B_{\rm bank}/(n'^2)\le w^2\Psi .
\]
The matchings in each tile may be treated separately.
All extra padded rows and columns may be supplied zeros after
lifting, or included in the budget explicitly.

## 2. Arbitrary per-cell degree bounds, not only permutations

For each base cell \((i,j)\) of the dense \(n'\times n'\)
matrix, suppose its D-by-D physical block has maximum degree
at most \(\Delta\), counting both sides. Each block embeds,
with duplicate added edges allowed, into \(\Delta\) perfect
matchings of its two tag sets. For example, pair remaining
degree stubs to make a balanced \(\Delta\)-regular bipartite
multigraph, and apply Hall repeatedly (each colour has one
edge per tag, and there is no restriction on duplicate edges
across colours). Include padded macroblocks in the completed
budget. For each colour, run the edge-permutation transfer
of RR-PERMUTATION-LIFT-MASK-TRANSFER.md using its own edge
permutation in each cell. The \(\Delta\) colours share the
same **saturated literal crossing bank**: the right tag
comes from whichever target edge and colour is used, but
all \(D^2\) tag combinations were paid once for each base
bank key. Private formulas are paid for each colour/tag
pair and used only to retain required outputs. Repeated
added edges or added off-mask pairs can be discarded after
evaluation. This evaluates the original mask on independent
data and costs at most
\[
      D\Delta P+D^2 B_{\rm bank},\qquad
      \frac{\mathrm{products}}{n'^2 D\Delta}
           \le1+(w-1)/\sqrt{k}+w\Psi
                         +(D/\Delta)w^2\Psi.
\]
Neither bank payments nor corrections reuse a product merely
because the base edges happen to have the same endpoints;
the key includes the ordered lanes and actual two physical tags.

## 3. From arbitrary masks to balanced macroblock degree bounds

Choose fixed numbers \(\lambda>0\) and \(\kappa\in(0,1)\)
sufficiently small/appropriate to satisfy
\[
      4\beta+\epsilon+2\lambda<\kappa c_0,\qquad
      \kappa<1-\epsilon-\lambda .
\]
Such choices exist by the strict theorem inequality. Set
\(d_0=\lfloor E/(N^{1+\lambda})\rfloor\) and
\(n=\lfloor N^\kappa\rfloor\). Degrees \(d_0\) grow by a
fixed power of N. Independently at each left and right
vertex, split its edges into batches of at most \(d_0\);
replace it by one clone per batch, copying its exact data
row/column. Original edges are not duplicated: each edge
has a unique pair of clones, so the resulting simple mask
still has E requested outputs in bijection with the original.
The number of clones on either side is between \(E/d_0\)
and \(E/d_0+N\) (omit original isolated vertices if desired).
Pad each side with isolates to
\(T=nD,\ D=\lceil(\lceil E/d_0\rceil+N)/n\rceil\), so
\(T d_0=E(1+O(N^{-\lambda}))\).

Partition each side into n blocks of D clones, via uniform
random permutations as an existence proof. For any vertex,
its degree into any block on the opposite side is
hypergeometric with mean at most
\(\mu=d_0/n=\Omega(N^{1-\epsilon-\lambda-\kappa})\).
Let \(a=1-\epsilon-\lambda-\kappa>0\), and set
\(\Delta=\lceil(1+N^{-a/4})\mu\rceil\).
A standard hypergeometric Chernoff upper bound gives failure
probability \(\exp(-\Omega(N^{a/2}))\) per vertex/block,
using the mgf upper \((1+(\mathrm{e}^t-1)D/T)^{d_0}\).
This mgf follows by expanding it as binomial moments
of sampling without replacement; each k-fold membership
probability is \((D)_k/(T)_k\le(D/T)^k\).
There are at most \(2Tn= N^{O(1)}\) tests, so there exists
a partition with all cell degrees bounded by \(\Delta\).
A deterministic exhaustive search for the first successful
partition suffices for the circuit theorem (conditional
expectations or a faster deterministic setup are separate).
All choices are made from the prescribed graph, never from
the matrix values. We now have
\[
 \begin{split}
 n^2D\Delta&=E(1+O(N^{-\eta_0})),\\
 D/\Delta&\le O(T/d_0)=O(N^{\epsilon+2\lambda})
 \end{split}
\]
for fixed \(\eta_0>0\). For the second estimate,
\(T/d_0=O(E/d_0^2)=O(N^{2+2\lambda}/E)\).
Padded isolates and original irregular degrees are thus
handled together, without paying a fixed factor >1.

## 4. Putting the parameters together

By the strict inequality in §3, choose \(\gamma<1\)
sufficiently close to 1 and a fixed \(\theta>0\) such that
\[
   2\beta<\theta\gamma\kappa,\qquad
   \epsilon+2\lambda+2\beta
                  +\theta\gamma\kappa<\gamma\kappa c_0 .
\]
Choose d the largest even integer \(\le\theta L\) in §1.
Then \(k=2^d\), \(w/\sqrt{k}=O(N^{-\eta_1})\);
\((D/\Delta) w^2\Psi=O(N^{-\eta_1})\) for some \(\eta_1>0\)
because \(\log_2 B=\gamma\kappa\log_2 N+O(1)\).
Also \(w\Psi=O(N^{-\eta_1})\) by weakening that last
exponent condition (same explicit exponent budget,
not by assuming \(D/\Delta\) grows).
Finally pad the macro n to n' as in §1:
\(n'^2/n^2=1+O(N^{-\kappa(1-\gamma)})\).
Include all these factors in §2 to give the theorem.
The same proof with no clone preprocessing, n=N and D the
lift size, gives the clean corollary: **every** D-permutation
lift of \(K_{N,N}\) has signed leading-one width \(N^\alpha\)
whenever \(D\le N^\delta\) and \(4\alpha+\delta<c_0\).

## Literature comparison and limits

- [Uznański's dense thin multiplication](https://github.com/izulin/thinmatmul)
  applies directly to the complete case and beats the
  \(4\beta<c_0\) range there. I do not see a direct derivation
  of the arbitrary-mask claim from its optimal dense formula:
  running it on each fixed pair of tags pays D² outputs
  per macro cell, rather than \(D\Delta\), and the unrelated
  permutations depend on both endpoints. Reads of the
  primary source's packed-interval/graded-linear map
  construction do not give the needed matching-local/private
  gate separation with a subleading *literal* key bank.
  This is a distinction between the certified methods,
  not a claim that the dense construction cannot be adapted.
- [The Time Complexity of Fully Sparse Matrix Multiplication](https://arxiv.org/abs/2309.06317)
  and [Output-Sparse Matrix Multiplication Using Compressed Sensing](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.APPROX/RANDOM.2026.40)
  concern input or whole-output sparsity (over some models
  or rings). In this task every unrequested output may be
  nonzero. Even after cyclically rotating the tensor so
  the mask becomes one sparse input, the output guarantee is
  \(Nw\) versus \(E\ge N^{2-\epsilon}\), not the large-output
  regime of almost-linear sparse algorithms. The relevant
  symmetric-input exponent at \(\sigma=1\) of the fully-sparse
  guarantee has shape \((0,1,r)\), \(r=\log_E(Nw)>0\)
  and exponent \(1+r>1\), so it does not yield this one.
  This is not a general sparse-MM lower bound.
- Kővári–Sós–Turán or elementary Bernoulli tail bounds show
  that among these masks there are examples for which
  rectangles alone are polynomially worse. With independent
  mask edges of probability \(N^{-\epsilon}\) and fixed
  \(\epsilon>0\), all rectangles obey
  \(e(A,B)\le O(AB/w+(A+B)\log N)/\log(1+N^\epsilon/w)\)
  with high probability by the mgf at \(1+N^\epsilon/w\).
  If \(\epsilon>\beta\), the same flattening and lane
  coverage argument as the lift note gives
  \(\Omega(Ew)\) total products for full dense physical
  rectangle calls, even with overlaps or off-mask blocks.
  This is a matched restricted-model separation, not a rank
  lower bound for arbitrary formulas. No priority claim
  against all literature is made.

### Selected-entry prior: explicit attempt to recover the leading coefficient

The genuinely matched references are
[Alman–Vassilevska Williams (AVW), arXiv:2610.06783](https://arxiv.org/abs/2610.06783)
and
[Karingula–Lovett (KL), arXiv:2610.15663](https://arxiv.org/abs/2610.15663).
Both allow arbitrary requested output masks (unlike the whole-output
sparsity papers). Both improve the naïve \(Ew\) operation scale for
suitable regimes. Their selected-output bounds are not equivalent to
this exact coefficient-1 ordered product claim.

- **KL.** Written in our N,w,E variables, their Theorem 2.1's
  count has a leaf upper
  \(\sum_{j=0}^{t}{t\choose j}6^j\min(E,N^2/k^j)\),
  \(t=\lceil\log_2 w\rceil\), in addition to its input work.
  There is one private leaf per requested output at \(j=0\),
  so this is closely related in spirit. For fixed
  \(w=N^\beta\) their condition \(w^{6k}\le N\) makes k
  bounded; at any fixed positive mask sparsity exponent
  and \(E=\Theta(N^{2-\epsilon})\), the displayed \(j=1\)
  upper term is \(6tE\), not \(o(E)\).
  The condition \(k\ge81\) of the stated theorem is in fact
  not met at the example \(w=N^{1/20}\). The obstruction
  here is to deriving our guarantee from their published
  count, not a lower bound against all KL-style pruning.
  Their shared intermediate products are not a bank of
  literal products of the eventual physical row/column pair
  inputs; in particular retaining those sums does not
  automatically make them liftable under arbitrary
  endpoint-dependent tags.
- **AVW.** Their Theorem 5, instantiated at width \(N^{1/20}\)
  and \(E=\Theta(N^{15/8})\), meets its density and width
  hypotheses (up to harmless rounding). It gives time
  \(\widetilde O(N^{2-1/360})\), whereas the product target
  here is \(E(1+o(1))\).
  The more general Theorem 25 states a positive exponent
  saving, not a leading coefficient. In the actual
  Lemma 11 pruning count, the order-one leaves have
  per-query budget \(9m\) and universe fraction
  \(9m/(L-m+1)\), with \(w=4^m\) and
  \(L=cm\) at fixed c. Consequently that bound alone
  does not squeeze the non-private leaves to \(o(E)\)
  on polynomially sparse arbitrary requests: the first
  shared term permits \(\min(9mE,\Theta(N^2))\).
  This is a failure of this direct comparison, not a
  prohibition on reworking the AVW construction.
- **Uznański.** Even its stronger thin exponent and
  quadratic total operations on dense rectangles do not
  directly solve a completed macroblock cell: a dummy
  tag pair still must not expand the total \(D\Delta\)
  active output fibres to \(D^2\). The lifted bank
  applies exactly because the dense private formulas
  can be evaluated independently on matching assignments,
  and their shared keys are fixed separable forms at
  the two physical endpoints. I did not identify that
  property in the dense packed-interval/graded-linear
  construction. The comparison with random masks above
  also rules out a full-dense-rectangle-only way of
  obtaining the same product count, even if off-mask
  outputs and overlaps are tolerated.

### Finite arbitrary-mask replay

Run `PYTHONDONTWRITEBYTECODE=1 python3 replay_dense_arbitrary_mask_near_one.py`.
Three nonregular masks are cloned at both endpoints,
partitioned into macroblocks, saturated by fictitious
multiedges, decomposed by explicit perfect-matching DFS,
then evaluated in the lifted width-two tape over M2(Z).
The original data values are copied unchanged to clones.
All 665 original targets agree, with exactly one chosen
owner per original output although the padded multigraph
has 4,548 edge instances and 93 physical duplicate
positions. All 4,548 padded outputs were independently
checked too. The 3,883 dummy edge instances and all
literal bank payments are charged; this small replay
does not estimate the asymptotic ratio.

### Deterministic polynomial-time circuit construction (apart from total data cost)

Existence-only exhaustive search of the macroblock partition is not
necessary. Using the mgf argument in §3, choose a rational
\(z=1+s\) of polynomial bit length with \(s=\Theta(N^{-a/4})\)
small enough relative to the margin in \(\Delta\). The expected sum
of potentials \(z^{X_{v,j}-\Delta}\), over all (vertex, opposite
block) pairs, is then <1 for each direction. Assign remaining
vertices to remaining opposite-side slots one at a time, keeping
the conditional expectation no larger than before. At a partial
assignment, the remaining random contribution to any individual
degree is hypergeometric with parameters: remaining slots,
remaining neighbours, and remaining slots of that block. Its
moment is the exact finite sum of binomial probabilities times
\(z^i\), multiplied by \(z\) to the fixed-degree contribution.
Thus all decisions can be performed by polynomially many
rational operations of polynomial bit length. A bad degree
\(>\Delta\) would make its potential >1. Balance is preserved
because only unused slots are candidates. This construction may
not be near-output time, but the result is an explicit circuit,
not merely asymptotic existence. The previous generator
conditional-expectation and augmenting path colour setup likewise
take polynomial time. None of these fixed coefficient operations
use input matrix data.
