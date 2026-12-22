# C1132. A hypothetical real octonion 17-term arc has pole at least 3m/2 and strongly compressed primitive heads

Let T be real octonion multiplication in orthonormal frames, let O=R[[ε]], and suppose that

    T + O(ε^m) = Σ_{i=1}^{17} η_i a_i ⊗ b_i ⊗ c_i,    m>0,

is a Laurent presentation with all three vectors per term primitive over O (some unit coordinate in each) and η_i nonzero. Write P_i=−ν(η_i), P=max_i P_i. For each mode X, let s_X(1)≤...≤s_X(8) be the Smith exponents of its 8×17 primitive-factor matrix; all are finite and s_X(1)=0. Then:

1. For every distinct pair of modes X,Y and 1≤k≤8,
   
       s_X(k)+s_Y(9−k) ≥ m.

2. For any choice of distinct modes A,B,C,

       P ≥ s_A(6) + [sum_j s_B(j) + sum_j s_C(j)]/8 ≥ m+s_A(6).

   In particular **P≥ceil(3m/2)**. In fact some twelve-product survivor set has sum of its original poles at least 18m.

3. The ranks of the three reduced primitive factor matrices are each at most six, and every pair of ranks has sum at most eight.

These are restrictions on real formal approximations, not a proof of border rank 18. C1078 already gives real Euclidean border rank ≥17. The ordinary rank ≥18 is independent and known from [Jain, arXiv:2608.16649v1, §§1–2](https://arxiv.org/html/2608.16649v1); the real two-pencil exact-rank estimate used there cannot be substituted into a real border argument. In the proof here the main new interface is keeping the integral Smith filtrations through **every** five-term cut, including arbitrary coalescence of short heads; the inverse identity itself is C1081.

## 1. Cyclic rotations, saturated cuts and the Smith witness

Each fixed nonzero input to octonion multiplication acts as a similarity with norm factor its Euclidean length. Fixing an output in the associated trilinear form also gives a similarity between the other slots: for fixed y, the adjoint of x↦xy sends z to a vector of norm |y||z|, and transpose gives the other orientation. Thus the same three-slice analysis applies in every mode permutation. Orthogonal integral frames over O exist for saturated Laurent subspaces: split their primitive lattice as a direct summand, its reduced dot product is positive definite, and apply Gram–Schmidt with positive square roots of units.

Fix five indices S. Their A-vectors are independent over R((ε)): more generally, six vectors cannot span dimension ≤5, since a primitive orthogonal three-space would kill all six products and leave ≤11. The Koszul flattening of the restricted target on that three-space has rank 24 by C1078; reducing modulo ε preserves its invertible 24×24 minor, whereas eleven simple terms give rank ≤22. For a five-set S choose U=(span a_S)^⊥. Its 12 surviving projected A-vectors are nonzero by the same rank comparison; write δ_i(S)≥0 for the coordinate (content) valuation of that projection, so the normalized short vector is primitive and the normalized scalar pole is P_i−δ_i(S). Full target conciseness modulo ε implies each factor matrix has full Laurent row rank.

In the frame from C1081 there is an integral orthogonal long operator V(U) for which

    ⟨b_i, V(U)c_j⟩ ≡ 0 (mod ε^m)        for all i,j outside S.

To recall why: the three-slice target can be transformed by an integral orthogonal output gauge to its skew quaternionic triple. There K^−1=(K−I)/2. The 12 two-dimensional individual term spaces factor the 24-dimensional Koszul map exactly and squarely. The inverse between different terms is zero and on the same term it is a skew operator. A single primitive w perpendicular to both normalized short terms has unit norm; the scalar pairing on w⊗b_i,w⊗c_j, with the appropriate output gauge, cancels the crossed part of K^−1. The perturbation of K^−1 has valuation at least m. Keeping the gauge inside V(U) recovers the formula without any division by the angle between a_i and a_j. It includes i=j and does not assume unit scalar poles.

Elementary Smith witness: for any primitive factor matrix X and k one can select k actual columns, then k integral linear combinations of those columns with coefficients of valuation at least −s_X(k) whose reductions are independent. In X=P [diag(ε^s),0]Q, choose k columns on which the first k rows of Q have a unit minor. Multiply those selected columns on the right by the inverse of that minor and then by diag(ε^{−s_1},...,ε^{−s_k}). In P coordinates, their first k rows are I and their later rows are integral because s_{k+1}≥s_k. Moreover, after projection orthogonally to the Laurent span of the selected k columns of X, **every** column projects to a vector of valuation ≥s_X(k+1) when k<8: subtract from it an **integral** combination matching its first k coordinates in Q. The residual X-vector has all coordinates in ε^{s_X(k+1)}O, and an integral orthogonal projector preserves this. These are two distinct uses of the same selected pivot; neither assumes that the ordinary reductions of the selected raw vectors are independent.

Select such witnesses for B at k and C at 9−k. Their combined labels use at most nine positions. Choose S of size five avoiding these labels. With the scalar pairing identity just established, if s_B(k)+s_C(9−k)<m then the two normalized Smith witnesses have perpendicular reduced spans under the invertible V(U). Their dimensions add to nine, impossible in dimension eight. This proves part 1 in all pairs. In particular every pair of Smith sums adds to at least 8m, and every pair of reduced ranks adds to at most eight.

## 2. Determinant budget and a fifth-Smith-pivot cut

For arbitrary S, the 24-dimensional Koszul map of the approximant has unit determinant. Its factorization as in C1081 is C_w D B_w, where C_w and B_w are integral square matrices (embed/project the two-dimensional short term spaces with integral orthonormal frames), and D has each two-by-two skew block with determinant of valuation −2(P_i−δ_i(S)). The long Smith factors can be extracted from the outside of both square factors. Explicitly, in long coordinates every column of C belongs to P_C diag(ε^{s_C}) O^8. Thus C_w factors on the left through I_3⊗[P_C diag(ε^{s_C})] (an orthogonal output gauge does not change this determinant valuation); similarly B_w factors on the right through its B-transpose. Hence

    2 Σ_{i outside S} (P_i−δ_i(S))
      = ν(det C_w)+ν(det B_w)
      ≥ 3 [Σ_j s_B(j)+Σ_j s_C(j)].

Use now S of size five given by the Smith witness selection in A with k=5. For all survivors δ_i(S)≥s_A(6). Since the survivor count is twelve, we obtain the first bound of part 2. Finally s_A(6)+s_B(3)≥m and s_B(3)≤s_B(6) imply that some s_A(6) is at least m/2. Use that mode's pivot cut to get total poles ≥18m. No pole has been assumed uniform; the bound is on the maximum primitive scalar pole of the original 17-term presentation. If desired, integrality of the saturated inverse diagonal also gives P_i−δ_i(S)≥0 individually, but that is not used in the estimate.

## 3. Exclude reduced head rank seven (or more)

The pair bounds already exclude eight, because every mode has a primitive vector and hence reduced rank at least one. Suppose reduced A rank seven, forcing reduced B,C ranks both one. Choose seven labels with independent A-heads. Cut by any five of these seven, leaving a pair i,j whose projected short heads are linearly independent modulo ε (the five raw columns are independent after reduction, so their saturated span reduces to the literal five-head span). By the off-diagonal part of the same square inverse calculation, the three pairings with the three target slice matrices on U of b_i,c_j all vanish in the residue. Indeed in pure-triple coordinates the inverse's scalar part already vanishes by §1, and its remaining short block is ρ(v)/2 where v collects the three pairings. Compressing this to the two distinct short perpendicular planes gives zero only when v=0: after an orthogonal change take the normals to be e_3 and cos θ e_3+sin θ e_2 with sin θ≠0; the cross products of the two perpendicular planes span R^3 (use e_1 and e_2 from the first and e_1 and cos θ e_2−sin θ e_3 from the second). Undoing the fixed output gauge does not change the stated slice vanishing.

Every reduced b_i,c_j is a nonzero multiple of the corresponding single long line. The one fixed nonzero octonion contraction z∈A obtained from these two lines must therefore be in the span of every five-subset of the chosen seven independent A-heads, since it is perpendicular to each U. The intersection is zero. This contradiction proves the rank-six ceiling; no inference is made that any rank-six chart is realizable.

## 4. Honest obstruction remaining

These inequalities alone do not reach P=2m, let alone exclude all poles. The common abstract list (0,m/2,m/2,m/2,m/2,m/2,m/2,m) for even m meets the pair and maximized pole inequalities at P=3m/2 (not claimed realizable). The missing step is a compatibility of the transversal Smith pivots and inverse off-diagonal relations across distinct five-sets. In particular the parent tape need not have common poles, and a single well-conditioned five-set cannot be assumed in the reduced special fiber.
