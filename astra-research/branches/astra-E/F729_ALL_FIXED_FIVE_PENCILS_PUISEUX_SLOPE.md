# F729. Projective completion: arbitrary fixed five-form coefficients

Private refinement of F728. The same lower bound

    Σ rank(Q_i) ≥ 4t + ceil(t/5)

holds for **every** fixed coefficient matrix M of a five-packet, two-level first-factor pencil

    ε² a_i a + ε² b_i b + c_i c + d_i d

with paired matrices Q_i such that ε²Q_i are regular. Arbitrary ramification remains allowed. No nondegeneracy of M or its auxiliary point configuration must be assumed. The constraints on the number, fixed two-level form, and pole order of the packets remain essential to the statement; it is not an unrestricted border rank theorem.

## 1. Projective interpolation data

The limiting flattening along the four first variables has rank 4. For the approximants its rank is at most rank M, since the four-by-five arc coefficient matrix is diag(ε²,ε²,1,1)M. Thus rank M=4 is necessary. Write λ for a nonzero kernel vector, and solve M A=e_a, M B=e_b over the constants. Then λ,A,B are linearly independent. Associate to node i its homogeneous column p_i=(λ_i,A_i,B_i) and leading representation

    P_i(0)=e_top⊗[A_i I,B_i I,0]+λ_i Z.

The space of weight rows span(c',d')=span(c,d) (here the latter symbols denote rows of M) is exactly the annihilator of the three columns λ,A,B. One may rescale each nonzero p_i via P_i'=P_i/s_i, p_i'=p_i/s_i, and simultaneously multiply all node weights by s_i. Choose finite projective representatives with λ_i'=1 and common representatives for coincident infinity nodes (λ_i'=0). If p_i=0 take s_i=1. Below omit primes. The two-dimensional weight space H_0 is still exactly the annihilator, now of the rescaled columns. Write h=αc'+βd' in those rescaled c,d moment rows.

Only finite projective clusters C (λ=1) have leading top kernel subspaces W_C. Distinct finite clusters have independent top kernels by the separating x-test of F728. Put d_C=0 for infinity clusters, which have full leading top rank t. If p_i=0 then all leading P_i(0) vanishes and we initially do not define its pivot. The coefficient on x,y input columns of W_C in a nonzero packet i is now the two-vector

    p_(i,C)=(A_i−λ_i A_C, B_i−λ_i B_C).

It vanishes exactly for i in C, and otherwise its slope is the projective line through C and p_i. One x,y test combination makes its first coordinate nonzero in all required instances.

For coincident nonzero packets i,j the contrast e_i−e_j lies in H_0. Exactly as in F728, r_i+r_j≥2t, hence a cluster of size s has rank sum≥st. These statements also hold for infinity clusters. If p_i=0 then e_i∈H_0 and r_i≥2t, from the rank 2t of every nonzero c,d moment. Let z count zero columns. Counting single clusters from their top ranks, repeated clusters by pair averaging, and the zero nodes separately gives

    Σr_i ≥ (5−z)t + 2zt − Σ_(single finite C) d_C ≥ (4+z)t.

So if z>0 the claimed lower is already true. Otherwise there are at least three noncollinear distinct projective points; z=0 and s_C≤3. Exactly the same expression for the total residual budget of the F728 pivots then applies:

    B=Σ b_i = U+4e+Σ_C (s_C−1)d_C ≤5U.

Here e=t−Σ_(finite C) d_C, infinity contributes d_C=0, and U=Σr_i−4t. These pivots match the largest nonzero x-test on all finite other clusters, not on infinity clusters, so the residual block rank remains b_i=r_i−(D−d_C(i)) also for i at infinity.

## 2. Transfer of the moment criteria

The regular quotient and gauge F728 §2 are unchanged, only using finite W_C. At leading order the weight coefficient test rows are h_i times the two coordinates of p_(i,C). They kill the constant vector since all h annihilate λ,A,B. Rank tests replaced by slopes about finite centers are therefore legitimate.

The bound on the residue of the gauge in the single moment criterion still holds. Indeed H̄|W_C comes from the leading physical bottom rows of packet i_C, and those equal λ_i_C Z_3. In particular H̄|W_C=0 when i_C is at infinity. If C meets the active support, choose any j∈C in it; then λ_j=1, and as before the leading residual of packet j has R_j^g(0)=0 and R_j^3(0) restricted to x_C equal to Z_3 on x_C. Thus the quotient kills H̄|W_C. When C misses support use exactly the same residual-rank charge b_j of one inactive j. The bound t≤B follows as before once the moment rows are injective in the regular gauge.

## 3. Projective geometric census

The F728 cases now concern projective points. At each finite point with four other distinct points, omit node j from h by solving Σ_i h_i λ_i=0 using λ_j=1. The remaining two equations are exactly orthogonality to the two coordinates of p_(i,j), so the F728 two-moment slope calculation is unchanged. For infinitely far points no tests are required (d_C=0).

If all five projective points distinct and no point has only two directions, the two-moment criterion passes. A point seeing only two directions gives either four collinear nodes and one outside, or two three-point lines meeting at that point. On a projective line, the independent weight relations are the annihilator of the representing two-dimensional linear subspace. Thus the four-collinear test with four active nodes from F728 applies unchanged at any finite center on or off that line. Concretely, at a finite point j on the line the remaining x-difference vector supplies exactly the one constraint on three active coefficients after eliminating h_j; outside, the four slopes are pairwise distinct. In the two-three-point-line case, their two triple-supported relations are independent because they have distinct supports outside the intersection. At least one relation has α≠0; for that single moment the on-line and off-line slope tests of F728 are unchanged. This allows either of the lines to be the line at infinity.

For repeated projective points, every twin contrast satisfies the same criterion whether its support is finite or infinite. If none has α≠0 then the unique double cluster and three singletons argument is unchanged: choose a c-bearing weight vanishing at one duplicate. This leaves an affine/projective dependence of exactly one representative per cluster. With three support nodes the dependence is collinear and the fourth point is outside; with four support nodes no triple is collinear. All necessary finite-center tests pass as before.

This completes the proof, including arbitrary zero entries of λ and rank-deficient candidate coefficient matrices (which cannot approximate the target). No high-pole subtraction has been used: permitting any Q_i with pole deeper than ε^-2 is a separate question, even though its common leading poles cancel at the tensor level.
