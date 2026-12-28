# Sharp universal nilpotency-controlled border subrank of higher algebra multiplication tensors

Independently reviewed theorem, 2026-12-28. This is general exact algebra, not a new scalar matrix multiplication exponent.

**Direct prior gate.** Chang, Gesmundo, Zuiddam, [Border subrank of higher order tensors and algebras](https://arxiv.org/html/2604.19872v1), Proposition 3.1 and the paragraph immediately after its proof (lines 393–424), give Qbar=1 for local commutative algebras of socle degree s when k>=2s+1, and also k=2s with top radical power dimension 1. They explicitly ask whether the universal cutoff 2s+1 can be lowered, e.g. to s+p with constant p. They give a sharp example only for s=1. Current arXiv, hexagon and GitHub searches for the exact scope (local algebra, socle degree, border subrank, sharp threshold, fiber product) yielded their April 2026 primary, not a solution to this question. We answer it negatively and give the sharp entire dimension-free extremum, including the dependence on top radical dimension. We do not solve the paper's separate fixed truncated polynomial algebra or iterated dense matrix multiplication gaps.

## 1. Statement

Let F=C (the lower constructions work over every field). A is a finite-dimensional unital local F-algebra with residue field F, maximal ideal m, m^(s+1)=0, m^s!=0, and dim m^s=r. Take s>=1, r>=1, k>=1. Associativity is assumed; the upper proof does not require commutativity. Let T_k(A) be the tensor of k-fold multiplication, with k input legs and one output leg. Denote exact subrank by Q, border subrank by Qbar.

For k>=s, the maximum, over all such A of arbitrary finite dimension, of either Q or Qbar equals

    q_* = min( floor(k/(k-s)), floor((k+r)/(k-s+1)) ),       (1)

where the first entry is +infinity at k=s. Both maxima are attained by the same explicit commutative algebra, which may moreover be chosen smoothable. For k<s both suprema are infinite, already on commutative smoothable algebras. For s=0 the local split algebra is just F and both are one.

In particular for each s, k=2s, r>=2, exact subrank two is attainable: the universal cutoff 2s+1 in the cited open question is optimal. For the r=1 subclass the known cutoff 2s remains. Formula (1) is stronger than the endpoint result, but is a maximum over dimensions and algebras, not a fixed-algebra classification.

## 2. Upper bound via two levels of instability

Fix q>=2 and any linear restriction of T_k(A) to q dimensions on all k+1 legs. In input leg i choose a basis in which the image of the residue functional 1* lies along e_0. It is enough to do this for generic restrictions (images nonzero), since the unstable locus for SL_q^(k+1) is Zariski closed. In the basis 1 plus a basis of m, multiplication terms with j radical factors have j<=s and output in m^j. Under the SL_q input one-parameter subgroup with weight q-1 on e_0 and -1 on other coordinates, every surviving term with j radical factors has weight at least k(q-1)-qj. This is a lower bound because a radical dual vector can also have an e_0 component. Set D=k-q(k-s), so the minimum weight is -D. If D<0 the restriction is unstable. This proves q(k-s)<=k is necessary for border subrank >=q.

Suppose D>=0 but r<q-D. In particular r<q. Choose an r-dimensional output subspace containing the image of m^s (padding if necessary), and a complementary subspace. Put output weight w on the first and -rw/(q-r) on the complement, where w is a positive rational such that

    D < w < (q-D)(q-r)/r.

Such w exists exactly because r<q-D (since r>=1). This is an SL_q one-parameter subgroup after multiplying all input/output weights by a common denominator. For the terms containing exactly s radical factors, the output lies in the first subspace and the weight is >=-D+w>0. For every other term the smallest possible weight is >= q-D-rw/(q-r)>0. Thus the whole tensor tends to zero under this subgroup, so is unstable. Hence q(k-s+1)<=k+r is also necessary: if this fails after the first bound then r<q-D and the argument applies.

All restrictions, including nongeneric ones, are unstable in either excluded regime by Zariski closedness and density. Their closure cannot contain the unit tensor of size q, which is SL_q^(k+1)-semistable (standard, also explicitly used in CGZ Proposition 3.1). Consequently the exclusion holds for border subrank, not merely exact subrank. This proves (1)'s upper bound. The same proof works over other algebraically closed fields wherever using the standard semistability of the diagonal unit tensor and closedness of the nullcone; the asserted complete frontier here is over C.

## 3. Exact lower including every endpoint

For k>=s choose any positive q satisfying both inequalities. If s=1, k=1 this is simply matrix rank dim A=r+1, attained by F plus an r-dimensional square-zero radical. If s=1,k>=2,q>=2, the inequalities force k=2,q=2,r>=2. Otherwise q=1 is automatic by restricting to the unit. Hence for the remaining construction all selected branch lengths can be positive.

Choose q branches with lengths s_i: min(q,r) branches of length s and all others length s-1. Add max(r-q,0) unused branches of length s. Define the commutative local algebra F[x_i]/(x_i x_j for i!=j, x_i^(s_i+1)), with the analogous relation for each unused branch. Its basis comprises 1 and positive powers on individual branches; all powers of the maximal ideal are the corresponding powers on each branch. The top power has dimension exactly r. For s>=2 the chosen lengths are positive.

There exist disjoint subsets C_i of the k input positions of sizes k-s_i: their total size is q(k-s)+max(q-r,0)<=k by the two inequalities. At input position p encode label i by 1 when p belongs to C_i and by x_i otherwise. At each position at most one label encodes 1; the other selected labels encode distinct independent variables. Decode the product by taking the coefficients of x_i^s_i for selected i (k>=s_i>=1). For a diagonal tuple label i the product is that monomial. Any mixed tuple producing a nonzero decoded coordinate i must have exactly s_i factors x_i and all others 1: a distinct nonunit variable would make the product zero, and powers other than s_i are killed or zero. Only positions outside C_i can contribute x_i, and there are exactly s_i of them. They must all choose label i. At each remaining position the only label encoding the unit is i, by disjointness. Thus the entire tuple is diagonal. This is literal restriction to the unit tensor, with no limit or characteristic assumption.

For k<s, arbitrarily many branches of length k and exactly r unused branches of length s suffice. Use the same input x_i on every position, so any mixed product vanishes, and output x_i^k identifies i. This proves unboundedness. The case q=1,k>=s can always use any algebra of the prescribed type and restrict all input and output to the unit.

All displayed witnesses are monomial downset algebras. Their smoothability also follows directly by replacing the coordinate-axis monomial point scheme by 1+sum s_i distinct points: origin and points t*a_{ij} e_i with a_{ij} distinct nonzero scalars per branch. Over C the evaluation matrix on 1, x_i^j has block Vandermonde after subtracting the origin row; for each branch the polynomial x_i*prod_j(x_i-t*a_{ij}) vanishes and mixed products vanish. The quotient is free on the stated basis by monic reduction and evaluation injectivity over C(t), with split generic fiber and exact stated special fiber. Thus the extremal examples are smoothable, no nonsmoothable mechanism required.

## 4. Reproducible exact checks

verify.py exhaustively checks disjoint-unit slot constructions, decoded basis products (using actual integer monomial multiplication), integer inequality equivalence and exact rational separating weights on finite parameter grids. These checks are finite controls of the proof, not empirical inference. Run bash replay.sh. Independent hostile proof reviews and exact coefficient replay passed (byte-identical). 
