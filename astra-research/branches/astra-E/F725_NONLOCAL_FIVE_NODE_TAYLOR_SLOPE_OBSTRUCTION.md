# F725. Linear slope loss in the five-node triangular pencil, even with arbitrary nonlocal packets

Private candidate refinement of F724. This is a barrier for one first-factor pencil and integer-Laurent pole schedule, **not** unrestricted border rank. Unlike F723 it allows globally nonlocal paired matrices and arbitrary leading contribution at the exceptional node. Target: width t of (a x+b y+d w, c x+d y, c w), with common a,b,c,d.

Force the five first-factor packets to have first forms ε²a+ε²z_i b+z_i²c+z_i³d, z_i the distinct fifth roots with z_0=1. Let Q_i(ε) be arbitrary paired 3t×3t matrices, each of valuation at least −2 in integer powers of ε. Assume rank over the Laurent field at most t for i≠0 and at most u for i=0. If the combined expression tends to the target, then **t≤43u**. Thus this architecture, even when trying to retain only a bounded part of the fifth packet and using totally nonlocal B/C mixing in all packets, cannot achieve 4t+O(1). No statement if rank is redistributed across the four regular packets, first pencils change, or intermediate fractional powers in this chosen ε schedule are introduced.

## Proof

Set P_i=ε²Q_i, all regular, and Z=P_0(0) of rank≤u. Leading Vandermonde moments show
  P_i(0)=e_1 ⊗ [a_i I,b_i I,0] − z_i Z,   i≠0,
  a_i=(1−z_i)/5, b_i=(z_i^(-1)−z_i)/5,
where e_1 means first output block; see F724. This formula follows by taking the five-node Fourier inverse with order-0 first two desired moments and then choosing the kernel sequence z_i to match the exceptional leading term. In particular b_i/a_i=1+z_i^(-1).

Decompose the physical width space W=U⊕V with v=dim V≤6u so Z is supported only in V-output, V-input blocks. Indeed factor Z=P R with intermediate dimension at most u, take V to contain the sum of the three output-block images of P (dimension≤3u), and take U in the common kernel of the three input-block maps of R (codimension≤3u) complementary to its intersection with that initial V. Extend V to a full complement of U. The same choice of U,V is made in all width blocks, so identities on W restrict to I on U; write t'=dim U=t−v. If t' is zero the claimed inequality already holds.

At each i≠0 pivot out the t'×t' first-output/first-input U block (leading a_i I). This produces a rank-t' piece of P_i whose U→U submatrix has the normal form from F724:
  [ I; ε G_{2,i}+O(ε²); ε G_{3,i}+O(ε²) ]
  [ a_i I+O(ε), b_i I+O(ε), ε V_i+O(ε²) ].
The remainder after this pivot has leading coefficients only on V→V, of some rank r_i≥v−u (rank-v base on V with a rank-u perturbation). Pivot out an invertible r_i minor of this leading V block. The correction it gives in U→U is of order at least ε², because both off-diagonal cross blocks to that pivot vanish at leading order; its order-2 coefficient has rank at most r_i≤v. Everything left is a regular matrix R_i of Laurent-field rank ≤t−t'−r_i≤u, vanishing at leading order. Its order-1 coefficient has rank ≤u and its order-2 coefficient rank ≤2u. This last assertion follows by taking a Smith factorization of ε^(-1)R_i over K[[ε]], factoring it through a rank-u free module, and expanding the first two Taylor coefficients of the product. The pivot corrections and R_i vanish identically on the top U output rows of the first pivot. Also the U→U part of P_0 has zero leading coefficient; its order-1 coefficient has rank≤u.

Compare order-1 conditions in the c,d moments restricted to row3 and input x,y of U. Put into one output subspace S⊂U the images, after projection onto row3 U, of the order-1 coefficients of all four residuals R_i and of P_0|_{U→U}. Its dimension is at most 5u. Modulo S the moment equations are homogeneous, since the V-pivot corrections start at order2. Using b_i/a_i=1+z_i^(-1), the three distinct moments of the G_{3,i} matrices are Σ z_i^k a_i G_{3,i}=0 for k=1,2,3 modulo S, just as in F724. The scalar nullspace is the constant sequence, so all G_{3,i} differ from one common G only by maps with image in S.

On top/w the order-1 c,d equations give Σ (z_i²−z_i³)V_i=0, exactly: the U pivot already gives all top U rows, and node0's two coefficients are equal and cancel when subtracting these moments. At order2 the row3/w difference of the c and d moments must be I_{t'}; node0 again cancels. Its main part Σ (z_i²−z_i³)G_{3,i} V_i has image in S because their common G part cancels. The four order-2 V-pivot corrections contribute a sum of rank at most 4v, and the four order-2 residuals contribute rank at most 8u. So t'≤5u+4v+8u, hence t=t'+v≤13u+5v≤43u. This also covers any numerical rank drops at individual leading nodes; r_i was defined from their actual ranks.

This is not derived by guessing from the finite cyclic monomial search F721; it allows arbitrary invertible gauges within packets, dense matrices, and arbitrary nonlocal Laurent mixing. The two essential limitations are the exact five-node first-factor pencil and the ε^-2 pole bound with integer orders in that pencil.
