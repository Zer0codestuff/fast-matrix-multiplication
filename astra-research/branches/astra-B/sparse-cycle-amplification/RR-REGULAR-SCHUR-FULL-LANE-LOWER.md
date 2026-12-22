# A full extra input dimension in exact rank for regular graph masks

**Theorem candidate, independent audit requested.** Let G be any
balanced D-regular bipartite graph, with N physical vertices on
each side and \(E=ND\) edges. Its width-\(w\) masked
matrix multiplication tensor is
\(\sum_{(i,j)\in G}\sum_{s=0}^{w-1}a_{i,s}\otimes b_{j,s}\otimes c_{ij}\).
Uniformly for \(w\ge2\), over every data field, as D grows,
\[
                     R(T_{G,w})\ \ge\
                 E+(w+1)N-O(N/\sqrt D).                    \tag{R}
\]
The O constant is absolute and need not depend on w. This result
is about **exact** rank and the additive correction above E.
It makes neither a border-rank nor a dense FMM exponent claim.
For the literal one-coordinate affine mask, \(D=Q,N=Q^2\),
this is \(Q^3+(w+1)Q^2-O(Q^{3/2})\).
The direct dense Vandermonde restriction already gives
\(E+wN+D-3\) from
[Yang v3](https://arxiv.org/html/2609.14393v3) plus the
ordinary lane rank lift; consequently (R) is not new for dense
D close to N. It supplies a full extra asymptotic N rather
than an extra D for balanced growing-degree sparse masks.
No user notification/publication or priority certification
is implied by this draft.

Proof strategy: the [Schur-prefix predecessor](RR-AFFINE-SCHUR-PREFIX-LOWER.md)
combines the adapted skew inequality and the C-originated
multipilot compression but only charges small blocks as a
direct lower. The change here is to use the **global** excess
budget to bound the output size of all small blocks, and then
apply coordinate Kneser again to the surviving large blocks.
This removes the need for any robust output-quotient rank lemma
in the main argument, any affine spectral mixing, and any
survival claim about zero blocks. It also removes a separate
high/low case division.

## 1. Reduce to width two; set up generic prefix ranks

It is enough to prove (R) for width two. For a width-w
decomposition, restrict A to two lanes, making the new tensor
use only the corresponding B factor subspace of dimension 2N.
Since the original tensor is B-concise, choose \((w-2)N\)
original terms whose B-factors are independent modulo that
subspace. Quotient out their span: it meets the retained
subspace trivially, so the exact width-two restriction survives,
and those terms vanish. This proves \(R_w\ge(w-2)N+R_2\)
with no assumptions on w as D grows.

Fix an exact width-two decomposition \(T(A,B)=W(\alpha(A)*\beta(B))\)
of length R, after extending the data field to an algebraic
closure. Products of term-coordinate vectors are denoted by *.
If \(R>E+3N\) we are already done, so assume \(R\le E+3N\).
Let \(K=\ker W\). For lane p(t)=(1,t) and annihilating
q(t)=(-t,1), and generic physical row \(u_0\), set
\[
 a_0=\alpha(u_0\otimes p(t)),\quad
 B_t(x)=\beta(x\otimes q(t)),\quad
 J=a_0*B_t(\mathbb F^N)\subseteq K,\quad
 F_u(x)=\alpha(u\otimes p(t))* B_t(x)\bmod J .
\]
Choose all term first-factors nonzero. Then the generic \(a_0\)
has full term support since the row-times-lane inputs span
the A input space. By physical conciseness \(B_t\) is injective,
so \(\dim J=N\). Products defining \(F_u\) vanish after W by
orthogonality of p,q.

Put \(d=D-1\), and select generic tests \(u_1,\ldots,u_d\).
Denote the span of the first i images by \(S_i\subseteq K/J\),
and its rank by \(r_i\), with \(r_0=0\). Generic rank here is the
maximum over the open locus where \(a_0\) has full support:
augment a generator for J (rank always N) with image generators
and test nonvanishing minors. One common nonempty open realizes
the generic ranks for every subtuple of generic tests. We also
choose \(u_0,\ldots,u_d\) to restrict to a basis at every right
neighborhood; this is a nonempty open by Vandermonde evaluation
at distinct physical rows. The intersection with the other
open sets is nonempty. Generic overlap submodularity gives
\(2r_i\ge r_{i-1}+r_{i+1}\) via two overlapping generic i-tuples.
In particular
\[
             \tau_i=r_i-r_{i-1}\le r_i/i\le 2N/i .
                                                               \tag{10}
\]
The last bound uses \(\dim(K/J)=R-E-N\le2N\).
Use \(j=\lfloor\sqrt D\rfloor\) (when \(D\) is large).

The iterated skew inequality already proved in the
[Schur-prefix note](RR-AFFINE-SCHUR-PREFIX-LOWER.md) is
\[
                    R\ge E+2N+(1-j/d)r_j-r_d/d .             \tag{11}
\]
Its inputs here are only the full-support normalization and
the neighborhood-wise row independence above, not any affine or
C4-free property. For clarity: Yang's standard commuting-diagonal
kernel map on d test vectors gives
\(dN+\operatorname{rk}H\le r_d+d(R-E-N)\).
Isolate the first row/column of alternating arrays in the skew
augmentation H. On the other output rows its image has rank
\((d-1)r_1\) and is killed by quotienting those rows by \(S_1\).
Repeating in the quotient yields
\(\operatorname{rk}H\ge\sum_{i\le j}(d-i)\tau_i\ge(d-j)r_j\).
This gives (11). The neighborhood test replaces unmasked row
independence in Yang's kernel proof, as recorded with signs and
characteristic-two checks in the predecessor.

## 2. Tangent compression and the common block partition

Modulo \(S_{j-1}\), every \(F_u\) has rank \(\le\tau_j\) since
adding one row test gives total rank at most the generic maximum
\(r_j\). The residual \(F_{u_j}\) attains \(\tau_j\).
Let P be its kernel in the *physical right space*.
The maximum-rank commutative pencil argument yields
\(F_u(P)\subseteq S_j\) for all rows u:
choose coordinates making the rank-\(\tau_j\) residual map
an invertible top block and otherwise zero. The coefficient of s
in each \((\tau_j+1)\)-minor of its sum with s times another
residual map is its top determinant times a bottom-right entry
of that other map. Since all ranks are at most \(\tau_j\),
the bottom-right block vanishes. This even covers \(\tau_j=0\).

Define
\[
                    S=\alpha(\mathbb F^N\otimes p(t))*B_t(P).
\]
It lies in K and has dimension \(\le N+r_j\). On its term-coordinate
support I take the stabilizer partition into indecomposable blocks
of the coordinate algebra; each block projector preserves S.
The product form and partition are rational/generic in the following
sense. On a Gaussian elimination chart for P, all spanning matrices
are rational functions in \(t,u_0,\ldots,u_j\). On a common nonempty
open locus, the rank, the support I, and the rank of \([S,\pi_D S]\)
for every coordinate subset D are constant. The finitely many
indicator projections with \(\pi_D S\subset S\) therefore determine
one constant partition. See [Mirandola–Zémor, Theorem 3.3 and
Lemmas 2.7–2.10](https://arxiv.org/abs/1501.06419). This step
does not yet use Kneser's dimension inequality.

Choose three snapshots from that locus with distinct t's and
their corresponding compression kernels \(P_1,P_2,P_3\) (all
codimension \(\tau_j\)). Put \(V_*=\cap_i P_i\) and
\(s=N-\dim V_*\le3\tau_j\le6N/j\).
For a block I_\(\ell\), let \(T_\ell\) be its partial tensor in
the original decomposition. Block projection invariance means
\[
                 T_\ell(u\otimes p(t_i),v\otimes q(t_i))=0
                       \quad (v\in V_*,\ i=1,2,3).
\]
The lane coefficient polynomial at fixed u,v is
\(M_{01}+t(M_{11}-M_{00})-t^2M_{10}\); with three roots it vanishes
coefficientwise. Accordingly after restricting **both right lanes**
to \(V_*\), \(T_\ell\) has the scalar lane identity form
\(M_\ell\otimes I_2\), with shared output space. This conclusion
does not require any one individual term to be lane invariant.

Also, **all inactive indices outside I disappear on this
restriction**: an inactive \(\beta_i\) vanishes on \(P_i\otimes q(t_i)\)
in each snapshot since \(a_0\) has full support there.
It vanishes in particular on \(V_*\otimes q(t_i)\); any two
distinct q lines span the width-two lane space. This is the key
extra fact for isolating the large blocks later.

## 3. The global small-block budget

Let C' be the output image of \(T|_{B=V_*\otimes\mathbb F^2}\),
dimension e'. Choose exactly \(E-e'\) original terms with
C-factors independent modulo C'. Their span is disjoint from C'.
Quotient it away: the restricted tensor remains isomorphic
and those terms die. For each block, project its surviving
output factors onto its actual image \(C_\ell\), identity
on that image (do this **independently per block**).
This preserves its partial tensor and its scalar lane identity.
Let \(e_\ell=\dim C_\ell\), and \(r_\ell\) be the number of
remaining slots in that block (zero factors are allowed).
Then
\[
                  r_\ell\ge e_\ell+\sqrt{e_\ell}.
\]
If \(e_\ell=0\) this is vacuous. Otherwise the physical tensor
\(M_\ell\) has concise physical input dimensions a,b with
\(e_\ell\le ab\). Lane restriction and ordinary rank lift on
the opposite input of \(M_\ell\otimes I_2\) gives
\(r_\ell\ge e_\ell+\max(a,b)\).
Because the inactive slots made no contribution, summing all
remaining blocks gives the original e'-dimensional output image;
in particular \(\sum e_\ell\ge e'\). Also \(\sum r_\ell\le R-E+e'\).
Therefore
\[
                              \sum_\ell\sqrt{e_\ell}\le R-E\le3N.
                                                              \tag{12}
\]
This bound is over **all** blocks, not just small ones, and
requires no bound on how many terms in a block became zero.

Call a block large if \(e_\ell>D\). There are at most
\(3N/\sqrt D\) large blocks by (12). Quotient out the span
of the images of the other blocks, after their individual
output projections. Its kernel on the retained C' is some
subspace H of dimension
\[
                        h\le\sum_{\ell\rm\ small} e_\ell
                                   \le3N\sqrt D .             \tag{13}
\]
Any image \(C_\ell\) may protrude beyond C'; only the intersection
with C' matters, and the inequality above holds either way.
The quotient of the restricted graph tensor now has a
decomposition using **only the original indices of large
blocks** (some of those terms also could have been killed).
No arithmetic theorem is used on the quotient tensor.

## 4. Kneser on the large blocks forces a large prefix

Let \(I_{\rm big}\) be the union of the original stabilizer
blocks counted large in §3, and use p from the fixed snapshot
on which S and \(r_j\) are evaluated. The following two rank
estimates concern the restrictions of the **original** term
codes to \(I_{\rm big}\).

- If X is the physical row space with \(\alpha(u\otimes p)\)
  zero on \(I_{\rm big}\), then all outputs of the restricted
  graph tensor on \(X\) times \(V_*\) in a dual correct B lane
  die in H. Choose physical pivot row coordinates of cardinality
  \(\dim X\), and pivot column coordinates of cardinality \(N-s\)
  for \(V_*\). Projections to those bases are surjective.
  On the edges between the pivot rows and pivot columns, the
  restricted input vectors produce independent edge coordinate
  units (choose unit restrictions on the two pivot sets).
  Thus the output image before quotient has dimension at least
  that many edges, which is at least \(D\dim X-Ds\) by
  D-regularity on both sides. Since that image is contained
  in H, \(\dim X\le s+h/D\). Hence
  \(\dim(\alpha(\mathbb F^N p)|_{I_{\rm big}})\ge N-s-h/D\).

- If Y is the subspace of \(V_*\) with
  \(B_t(Y)|_{I_{\rm big}}=0\), test B on that wrong lane
  and A on its appropriate matching dual lane (not p).
  All outputs before quotient again land in H. Pivot
  columns of Y, with **all** physical left rows free, supply
  \(D\dim Y\) independent edge projection coordinates by
  the same argument. Hence \(\dim Y\le h/D\). Since \(V_*\)
  is contained in the chosen P,
  \(\dim(B_t(P)|_{I_{\rm big}})\ge N-s-h/D\).

Here the simultaneous input-to-output argument is on the
*fixed original graph tensor* before its output quotient.
No inference from sparse support of individual rank-one
terms is needed. The reason vanishing encodings imply
“outputs lie in H” is that after the two quotient steps
the only remaining terms are the large-block terms; an
input annihilating their respective factor annihilates the
entire quotient. The first output pivot quotient is
injective on C', so H is the only loss for tested inputs.

On the union of complete stabilizer blocks \(I_{\rm big}\),
the projected Schur space is the product of those two
restricted codes and has stabilizer dimension exactly
the number of included blocks (a finer indicator would
split an original primitive block). The dimension lower
bounds above are positive for large D, so the space is
nonzero and Kneser's dimension inequality applies.
Therefore
\[
 \begin{split}
 N+r_j
   &\ge\dim(S|_{I_{\rm big}})\\
   &\ge 2N-2s-2h/D-\#\{\text{large blocks}\}
      =2N-O(N/\sqrt D).
 \end{split}
\]
The last step uses \(j=\lfloor\sqrt D\rfloor\), (10), (12),
(13). This forces \(r_j\ge N-O(N/\sqrt D)\).
Since \(r_d\le2N\), substituting in (11) gives
\(R_2\ge E+3N-O(N/\sqrt D)\). The width rank lift in §1
completes (R).

## 5. Scope checks and independent falsification points

The affine RR mask serves as an example, but no step needs
label-field coordinates, expansion, C4-freeness or a tape.
The all-fields statement is for **tensor rank**, with the
base-field extension only in the permissible lower-bound
direction. This is still compatible with a dense leading-one
arithmetic statement and with arbitrary graph disjoint blocks.
A convincing attempted falsification should check the
large-block restriction (both physical pivot estimates),
the exact stabilizer dimension after deleting a union of
blocks, and absence of inactive-term contributions after the
three lane tests. Small-block removal cannot be done on arbitrary
subsets of a block without potentially changing stabilizer
dimension. No border-rank inference is made here.

## 6. Explicit finite inequality, replay, and prior comparisons

For width two, set \(c=(R-E)/N\) and choose \(1\le j\le D-1\).
Replace the small-block cutoff above by \(D/2\): equation (12)
gives
\[
  2h/D+\#\{\text{large blocks}\}\le
       \sqrt{2/D}\sum_\ell\sqrt{e_\ell}\le cN\sqrt{2/D}.
\]
It also gives \(s\le3\tau_j\le3 r_j/j\) by (10).
The Kneser comparison therefore says
\(r_j(1+6/j)\ge N(1-c\sqrt{2/D})\). If its right-hand side
is negative this is tautological; likewise when the two lower
factor-dimension estimates in §4 fail to be positive, the
intermediate target \(N-2s-2h/D-\#\{\text{large blocks}\}\)
is negative and the estimate is automatic. Since
\(r_d\le(c-1)N\), (11) implies for \(D\ge4\)
\[
 \frac{R-E}{N}\ \ge\
   \frac{2+a+1/(D-1)}{1+a\sqrt{2/D}+1/(D-1)},
 \qquad
 a=\frac{1-j/(D-1)}{1+6/j}.
\]
The right side is below 3, so the case \(R>E+3N\) stays automatic.
Taking \(j\) near \(\sqrt{6(D-1)}\) gives the displayed asymptotic
error with an explicit finite coefficient. For larger widths add
\(w-2\) by lane rank-lift. This coefficient is lower-bound
arithmetic, not a numerically found circuit or tightness claim.

Replay `python3 replay_rr_regular_schur_full_lane_lower.py`.
This finite interface test in characteristic two and odd
characteristic uses a 7×7 balanced complete graph (not intended
to beat dense rank on that fixture), with non-coordinate
right restrictions on two independent triples. It produces
35 output image dimensions, kills 14 output pivots, and
has 14 retained large blocks on which it independently
checks the 7-dimensional A code, 4-dimensional B code,
and stabilizer count exactly 14. Two deliberate inactive
terms vanish on both restricted lanes, and deleting only
a proper subset of a primitive large block is a replayed
mutant that splits its stabilizer. The
[affine predecessor replay](RR-AFFINE-SCHUR-RANK-LOWER-REPLAY.json)
and [prefix replay](RR-AFFINE-SCHUR-PREFIX-LOWER-REPLAY.json)
separately exercise moving compression kernels and skew ranks.
These exact finite proofs of interfaces do not estimate the
optimal tensor ranks of their fixtures.

Prior-art checks use the same physical output restriction:
[Yang's dense inner-width-two lower](https://arxiv.org/html/2609.14393v3)
and the literal Vandermonde reduction in §5 yield the precise
matched dense baseline. For general partial output masks
[Vrana, *Partial and weighted matrix multiplication*](https://arxiv.org/abs/2408.15728),
Theorem 4.9, gives a reduction from asymptotic support-rank
upper bounds to a weighted multiplication exponent, not this
exact additive lower on single tensors. Schönhage's
[partial and total multiplication](https://doi.org/10.1137/0210032)
addresses reductions via earlier partial masks and approximate
rank; cutting off arbitrarily many outputs does not make
dense lower bounds carry over as output-size additive lower
without preserving the remaining dimension. Modern
[Alman–Vassilevska Williams](https://arxiv.org/abs/2610.06783)/
[Karingula–Lovett](https://arxiv.org/abs/2610.15663)
selected-entry algorithm results compare times, not an
exact ordered-product lower with this affine/regular mask.
None of these comparisons is a comprehensive priority check,
and no claim of novelty on the dense case is made.
