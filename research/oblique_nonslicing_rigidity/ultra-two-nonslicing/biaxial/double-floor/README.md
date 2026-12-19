# The exact twice-cover floor and its sharp pairing law

A target is a **single ordinary** matrix product of format (m,n,p). A
call of format (a_i,b_i,c_i) takes separately sandwich-encoded inputs:
a constant matrix on either side of each input. A constant linear
output decoder for a call may be completely arbitrary. The field is
arbitrary. Border means that the same wrappers have Laurent-series
coefficients and their sum tends coefficientwise to the target.

The three main results are:

1. **Every field has a growing exact–border gap approaching a factor of
   two.** For uniform calls, a|m, c|p and n/2≤b<n, write D=mp/(ac).
   The exact optimum is 2D; the border optimum is ceil(Dn/b). Example:
   (n,n,n) using (1,n−1,n) calls needs exactly 2n, vs n+2 in the border.
   The borders have all three wrappers sandwiches. The exact lower bound
   holds even with arbitrary output decoding.
2. **Heterogeneous inner widths at the exact floor admit a complete
   classifier.** Let the outside widths be uniform a,c. Of the available
   L calls let F have b_i=n. For F≤D, L≥2D−F is necessary. At
   L=2D−F the remaining calls must admit a pairing whose widths sum to
   at least n in every pair. Under a|m,c|p this is also sufficient,
   in every field. This requirement can fail even with strict volume slack.
3. **Below the twice-cover floor the border necessarily uses unbounded
   coefficient mass** over R: for max b_i<n, Σa_i c_i<2mp and
   reshuffled operator-norm error ε, the sum of product operator norms
   is at least C(1−ε)^2/ε, with C>0 independent of the wrapper.
   No choice of basis inside the rank factorizations removes this
   cancellation requirement. The [sharper tradeoff](CONDITIONING.md)
   makes the optimal necessary exponent grow from 1 to D−1 as
   one reduces the call budget toward D+1.

These are results for fixed-resource layouts. In particular, they are not
tensor-rank lower bounds for unrestricted ordinary matrix multiplication.

## Reshuffling: where the sandwich restriction enters

Let H denote the product of the two outer coordinate spaces, with
h=mp. Coefficient axes can be regrouped to give the identity
I_H⊗I_n on H⊗K^n. The two constant input maps on the shared index
compose to a matrix Y_i of rank≤b_i. The two input maps on the outer
indices compose with the output decoder to give a matrix K_i on H
of rank≤a_i c_i (its row space is contained in the product of the
two outer encoder spaces). Thus the reshuffled sum is

    Σ_i K_i⊗Y_i.                                               (1)

The only ancestry property needed below is the two individual rank
bounds. A full-sandwich wrapper, which also factors K_i over the two
outer axes, is a permitted special case. Regrouping is an exact
permutation of the coefficient equations.

## Exact lower bound by a full-support relation

Discard terms with K_i=0 or Y_i=0. If needed extend a finite base field
to an infinite one; this does not change any matrix rank or width.
Every non-scalar Y_i has a nonzero image in End(K^n)/span(I_n).
There is a single functional f with f(I_n)=0 and f(Y_i)≠0 for
every such term: finitely many proper hyperplanes cannot cover
a vector space over an infinite field.

Normalize each nonscalar Y_i by dividing it by f(Y_i); multiply
its K_i by f(Y_i) to compensate. Write each normalized outer term
K_i=P_i Q_i with width r_i=rank(K_i) over an auxiliary space E_i;
concatenate the P_i and stack the Q_i to P,Q. Equation (1) gives

    P Q=0.

Let C be the combined outer contribution of the scalar Y_i terms,
with each scalar absorbed into its K_i. Applying a functional g
with g(I_n)=1 gives

    P diag(g(Y_i) I_{E_i}) Q = I_H−C.

If F_0 scalar terms survive, rank C≤F_0 ac and both P and Q have
rank at least h−F_0 ac. Since im Q⊆ker P, the non-scalar terms
therefore require Σr_i≥2(h−F_0 ac). In particular all proper
inner widths imply Σa_i c_i≥2h without any uniformity.
For uniform outside widths and F≤D, every scalar survivor must be
from a full-width call, and

    (L−F_0)ac ≥ 2(h−F_0 ac),    L≥2D−F_0≥2D−F.

Unused calls in this inequality still count toward L. At equality all
F full-width calls survive as scalar terms, all other calls survive and
have rank(K_i)=ac, and rank P=rank Q=h−F ac. In fact C and I_H−C
are complementary projections: their images sum to H by the identity
and their ranks sum to h; on either image the other projection is zero.
Every proper K_i maps into im(I_H−C) (because that is im P) and
vanishes on ker(I_H−C) (because that is ker Q). Restrict to the image
and replace h by h−F ac. So the equality proof may assume F=0.

## Rigidity at equality and pairing

Now E=⊕ E_i has dimension 2h, and S=im Q=ker P has dimension h.
Every functional f' annihilating I_n makes D_f'=diag(f'(Y_i) I_{E_i})
preserve S, since P D_f' Q=0. Since the Y_i are normalized, put i,j
in the same class if Y_i−Y_j is scalar. Over the infinite field one
f' separates every pair of distinct classes (avoid finitely many
hyperplanes). Its diagonal spectral projections are polynomials in
D_f', so S is the direct sum of its restrictions S_J to class spaces
E_J=⊕_{i∈J} E_i.

Choose g(I_n)=1. The map S→E/S represented by D_g is an isomorphism:
upon identifying the domain with H by Q and the quotient with H
by P, it equals I_H. It splits by classes, so dim(E_J)=2 dim(S_J).
Every single eigenspace of D_g inside E_J has dimension≤dim(E_J)/2.
Indeed it intersects S_J trivially: any such vector otherwise maps
to zero in the quotient. If i,j in the same class have different
g values, their Y_i−Y_j is a nonzero scalar I_n, so b_i+b_j≥n
by subadditivity of matrix rank.

In each class, all widths b_i<n/2 must thus share a single g value.
Each call contributes the same dimension ac. The corresponding subtype
uses at most half the calls in that class. Pair its short calls
injectively with calls of other g values in the class, every such
mate compatible. All remaining calls have widths≥n/2, and their
global total is even, so pair the remainder arbitrarily. This proves
necessity over the original field: pairing is a statement about
integers, and the extension was used only for the proof.

Sufficiency when a|m and c|p is completely integral. Tile H into D
outside rectangles. Assign each of the F full calls its own tile;
assign each remaining tile one compatible pair and split n into
two disjoint sets of sizes at most their widths. Ignore any spare
inner slots. The resulting wrappers, including the decoder, are all
sandwiches. To decide pairing simply sort the widths and check the
smallest with largest, next smallest with next largest, etc.
If the smallest has some compatible mate, replacing it by the largest
can preserve any perfect pairing by swapping mates, proving the greedy
test inductively.

For instance, take m=2, n=8, p=1, outside a=c=1, with four
proper calls. The width multiset (1,5,6,6) has total width 18>16
and passes the twice-cover count, but cannot pair at all. The multiset
(2,4,4,6) does pair and yields an integral exact layout. Both have
border layouts using the very same respective menus.

## Border result, including heterogeneous menus

If a|m,c|p, the border has no pairing obstruction: exactly the
volume requirement Σ b_i≥Dn suffices, even with all three wrappers
sandwiches. Necessity follows from reshuffled rank, which is at most
Σac b_i in each family and is upper bounded by the same number in
the limit (determinantal equations). The previously checked
[Laurent construction](../universal-border/README.md) is recalled here
for reproducibility.

Trim the widths to total Dn and lay out the call slots consecutively
against the cyclic list of n contracted coordinates; b_i≤n ensures
a call does not repeat a coordinate. Each coordinate occurs in D calls.
Give call i the distinct node x_i=t^i, and for each contracted coordinate
give its D calls the Lagrange weights
λ_i=1/∏_{j≠i}(x_i−x_j) on those D nodes. Across the D outside
blocks, the input and output vectors have powers 0,...,D−1 and
D−1,...,0 respectively. These vectors factor across the two outer
axes: write a block label as α+(m/a)β. A reshuffled coefficient
of a pair of blocks is thus Σλ_i x_i^k, with k=D−1+label(input)
−label(output). For k<D−1 the sum is zero; for k=D−1 it is one;
for k>D−1 it is a homogeneous polynomial of positive degree in the
nodes and tends to zero (equivalently, reduce z^k modulo the monic node
polynomial and take the coefficient of z^(D−1)). Everything is valid
in the native Laurent field. Inflate these scalar block coefficients
by the outside tile identity matrices.

This gives the exact and border optima in item 1. For a growing family
tight also in volume, take (m,n,p)=(n−1,n,p) from (1,n−1,p).
The exact count is 2n−2; the border count is n. Their ratio tends to
two. The ratio cannot be exceeded within the uniform
a|m,c|p,n/2≤b<n regime, since the counts are now explicit.

## Quantitative cancellation over R

Take S=ΣK_i⊗Y_i with operator-norm residual
ε=||S−I_H⊗I_n||_2<1 and total Σ rank K_i<2h. Discard zero terms
and normalize every retained Y_i to Frobenius norm 1, absorbing scale
into K_i; write M=Σ||K_i||_2 in this normalization. Use SVD-based
factorizations K_i=P_i Q_i, so ||P||||Q||≤M for the block factors.

The normalized trace functional g(Y)=tr(Y)/n has |g(Y_i)|≤1 and
norm at most 1 as a contraction in the reshuffled operator norm:
it averages n orthogonal coordinate compressions. Hence
||P D_g Q−I_H||≤ε. Using this and its transpose, P and Q each
have rank h and their smallest nonzero singular values satisfy
σ_h(P)σ_h(Q)≥(1−ε)^2/(||P||||Q||).

There is a Frobenius-norm-one traceless functional f with
min_i |f(Y_i)|≥δ, for a constant δ depending only on n,L,max b_i<n.
Indeed the traceless projection of each Y_i has Frobenius norm at
least sqrt(1−max b_i/n), by |tr Y_i|≤sqrt(b_i)||Y_i||_F.
A standard Gaussian in dimension d=n²−1 has length≤2sqrt(d)
with probability≥3/4 by Markov, and avoids the L small inner products
of size sqrt(1−max b_i/n)/(4L) with probability≥3/4 by the Gaussian
density bound and union bound. Normalizing gives
δ=sqrt(1−max b_i/n)/(8L sqrt(d)). Contracting by such f has operator
norm at most sqrt(n), by a singular value decomposition of its
matrix (its trace norm is at most sqrt(n)).

The two h-dimensional spaces D_f im Q and (ker P)^perp intersect
nontrivially in E since dim E<2h. Apply P D_f Q to a nonzero vector
whose intermediate vector lies in the intersection. This bounds
||P D_f Q||_2 below by σ_h(P)δσ_h(Q), while the residual bounds it
above by sqrt(n) ε, because f(I_n)=0. Thus

    Σ||K_i||_2 ||Y_i||_F ≥ δ(1−ε)^2/(sqrt(n) ε),

with weights expressed in the original normalization. This does not
assume rounded arithmetic and is not a bound for unstructured
matrix multiplication. At ε=0 use the earlier exact argument.

## Exact local replay

`python3 -B biaxial/double-floor/replay.py` checks the matching law
against exhaustive pairings, evaluates every coefficient of integral
endpoint layouts, and independently tests the Laurent limits at the
operator level by clearing common polynomial denominators.
No network or module dependencies. Nothing was published.
