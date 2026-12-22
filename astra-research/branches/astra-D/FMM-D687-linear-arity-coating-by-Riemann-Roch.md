# D687. A linear-cost exact coating over large square fields

Private, separate from the C887/D686 all-finite-field growing-arity highlight. Fix K=F_(q²) where q is a fixed prime power >=8. Replace the O(k³) Frobenius/Boolean coating cost per old anchor by **O(k)**, with deterministic O(k² log n) feature sites. Then for fixed rational 0<alpha<1, both exact fixed-level connectivity in the usual physical symmetry quotient and the first-reduction problem remain PSPACE-complete on ordinary square matrix multiplication schemes with arbitrary constant-count replacements of at most floor(n^alpha) terms. The hard input count may be taken to be

    O(n^(omega_K+eps+alpha) + n^(1+3 alpha) log n)

for any fixed eps>0. This permits alpha=3/5 with subcubic product count when omega_K<2.4. The hard count tradeoff is the point: C887 gives a broader α-range over every finite field, with cubic rather than linear per-anchor cost. D687 does not infer a better matrix multiplication algorithm. No priority claim or posting.

## 1. Constructible one-point data

Use the second Garcia–Stichtenoth tower over K, with F_0=K(x_0), x_(i+1)^q+x_(i+1)=x_i^q/(x_i^(q−1)+1). At floor i take the D_i=q^i(q²−q) rational evaluation places over the q²−q completely splitting x_0-points, away from the single rational place P∞ over infinity. The known genus bound is g_i<q^(i+1) (equivalently, the usual genus formula indexed by the level i+1). Thus

    D_i > (q−1) g_i.

Choose the least sufficiently large floor so that (q−7)q^(i+1)>3k+4 (or use k+1 in the circuit setting). Then D_i−1>3(2g_i+k) and D_i=O_q(k). Standard explicit tower algorithms from Shum–Aleshnikov–Kumar–Stichtenoth–Deolalikar compute/evaluate bases of one-point RR spaces at all these places in time polynomial in D_i. The relevant one-point case is not a request for a generic black-box sampler of curves. Sources: [García–Stichtenoth tower](https://doi.org/10.1006/JNTH.1996.0147), [Shum et al. construction](https://ieeexplore.ieee.org/document/945244), and [Guruswami–Xing–Yuan, §§1.5 and 2, explicit split places and construction discussion](https://arxiv.org/abs/1712.10052). All field operations are in fixed K.

## 2. A linear-cost stencil from the cubic evaluation relation

Fix one evaluation place P0. Write D=(2g+k)P∞ and V=L(D). Set U={f∈V:f(P0)=0}, and choose a basis f_1,...,f_b of U. At every remaining eval place P use feature vector phi(P)=(f_j(P))_j.

Any <=k such feature columns are independent: for P0 and a set of t<=k other distinct positions the evaluation map V -> K^(t+1) is surjective. Riemann–Roch gives the dimension difference exactly t+1, since deg D−(t+1)≥2g−1. Restricting the first evaluation to zero yields independent/unconstrained values on the rest. In particular every remaining node feature is nonzero and the P0 feature is zero.

There are weights lambda_P over K, with lambda_(P0)=−1, satisfying

    sum_{P eval place} lambda_P f(P) = 0 for every f in L(3D).

Indeed if the P0 evaluation functional on L(3D) were outside the span of the other evaluations, there would be a function nonzero at P0 and vanishing at every other evaluation place. Its at least D_i−1 zeros would exceed its permitted pole degree deg(3D). This is impossible for a nonzero function. Find the weights by exact linear algebra on the evaluation matrix. Nonzero weights away from P0 can be retained; zero weights are omitted.

At each tag g, multiply the node vector by the tag feature exactly as in C882: psi(g) tensor phi(P). The tag feature has O(k log n) coordinates (Vandermonde over an extension of K then expand in a K-basis); the node feature has O(k), yielding O(k² log n) total. Every coordinate as a function of P **still belongs to L(D)** at a fixed tag, since the tag only gives constant K coefficients. This survives the K-linear MDS encoder of D685 and coefficientwise suppression at a coordinate anchor. For any at most k distinct nonorigin tag-node pairs, the distinct tags can be separated by dual functionals, and node independence applies within each group. Selecting a physical feature code of distance k+1 handles at most k damaged sites. No additional k-fold repetition is charged. The guard/bulk/disjoint-coordinate restrictions are the same as D685/C887.

For one chosen anchor U0⊗V0⊗W0, the factor coefficients are constants plus linear maps of the features. Each belongs to L(D), since constants are in that space. Products of three coefficients belong to L(3D), hence their weighted eval sum vanishes. At P0 the feature vanishes, and lambda_(P0)=−1, so the sum over P != P0 is literally the desired anchor, with lambda_P absorbed in one factor. For a null circuit omit the origin term entirely by setting the anchor factors to zero. A nonzero-weight designated node is chosen, and its nonzero feature can be mapped to the D683/C885 trigger as in D686. If a separate (k+1)-wise probe is wanted, take the same construction at k+1. This gives O(k) nonzero products per anchor for either anchored or null use. A factor bank remains independently protected after dropping the zero-weight terms.

Within this particular design class the linear order is optimal, with t>=2k: choose a linear functional annihilating the third-leg anchor but not one displayed third-leg factor (they are not proportional because of the live feature). This yields a nonzero relation of s<=t paired AB dyads. On those s terms the two factor banks both have rank at least min(s,k), and the diagonal weights on the surviving s are invertible. Sylvester's rank bound gives rank at least 2 min(s,k)−s, positive for every 0<s<2k. Hence a shorter coating cannot sum back to the anchor. This is not a lower bound for all possible reductions or all gadget designs.

## 3. Resource count when plugged into the integrated proof

Take n=(S+C)^c for sufficiently large fixed c, k=floor(n^alpha), and use C887's single wired source + O(k) purely local probe copies for the first-reduction predicate. The duplicated core has O(Sk) coordinates and anchors, with band-support separation from constant rank-profile guards in the quotient case. The finite-field feature count O(k² log n) is o(n²) for alpha<1. Choose c with 1/c<alpha, so S k is absorbed by k² log n. Use the same t-row feature margin with extra 40 rows, and exact bulk on side n−margin by restriction of a fixed efficient recursive seed. The T_n−T_bulk border adds O(n² + n k² log n) coordinate anchors; the rest is O(Sk) sparse core/guard correction plus O(n^(omega_K+eps)) bulk anchors. Multiply by O(k) rather than O(k³), and absorb n²k by the bulk term. This gives the stated two summands. C887's literal packet separation uses only individual ≤k-wise independence and coefficient exactness, both verified above, so no change to the NCL readout or trigger geometry is needed.

This scope is for fixed large square K. A naive trace descent to smaller fields might expand a single E-valued node into extra K-term factors sharing rays; that destroys the individual ≤k-wise property needed by literal packet separation. No binary or strict-ternary low-count improvement is being claimed. The result is a search-hardness resource tradeoff, not a multiplication record, and inherits all C887 limitations on temporary count increases and the identity of the starting scheme. No publication.
