# A quantitative product-count / Euclidean growth tradeoff for selected dots

Internal exact theorem over the real or complex numbers. Let a simple physical mask have E requested edges, width w≥2 and u=min(w,n_L,n_R)≥2 after discarding isolated input vertices. For any ordered bilinear decomposition of its selected dot product tensor with R paired products, denote its Dai–Lim growth factor by

    S=Σ_g ||a_g||₂ ||b_g||₂ ||c_g||₂,

where a_g,b_g are its actual physical numerical input factor arrays and c_g its output coefficient vector. With n=Ew,

    S² ≥ n² + (n−R)_+²/(u−1).                         (1)

The tensor nuclear norm is n, and attaining it requires at least n products (the ordinary formula attains both). This is an intrinsic statement over all factorizations, not a local bank/routing model. For width two and R/E→1 it forces S ≥ (sqrt(5)/2−o(1))·(2E). Growth factor is a norm-based numerical-stability proxy, **not** a lower bound on every implementation's roundoff error or Word RAM time. The Pareto curve is a lower bound, with no assertion of sharpness except the nuclear-optimal endpoint. If u=1, R≥n already by the standard input/output block reshaping; no division by zero.

## 1. One proof, using exact edge indexing

Write a gate's input factors as matrices U,V with row indices their physical vertices and lane width w, and output vector c. Put λ=||U||_F ||V||_F ||c||₂; ignore zero terms. With the usual Hermitian inner product on coefficient arrays and actual mask tensor T, let s=Re〈T,g〉/λ (T has unit real coefficients). Then

    |s| ≤ ||P_mask(U V^T)||_F / (||U||_F||V||_F)
        ≤ ||U V^T||_F/(||U||_F||V||_F)
        ≤ σ₁(U)/||U||_F ≤ 1,

also with U,V interchanged. Complex factors remain *bilinear* U V^T; the norm inequality uses the conjugate-transpose adjoints as usual. Here P_mask is coordinate projection on actual requested pairs, not a change of basis or completing holes. In particular S≥Σ_g λ s=〈T,T〉=n, proved by the unit dual T; one gate per edge and lane attains n. This extends the dense nuclear-norm result to arbitrary simple masks immediately; the new part is the quantitative deficit.

We use the earlier edge/lane reshaping `RR-MASKED-EDGE-LANE-FLATTENINGS-NONLOCALITY.md`: rows (e,l), columns (f,r), and cell coefficient (physical i_f on lane l, physical j_f on lane r, output e). On T this is the n×n identity; on one gate each column is v_{j_f,r}(c⊗u_{i_f}). Choose the input orientation so `min(w,n_side)=u` and its U is on the unsummed (l) row lane. Replace U by a best Frobenius rank-one approximation U_1, keeping V,c unchanged, in each gate. Then the reshaping of the sum of those approximants has rank ≤R, even if the approximation is not a decomposition of T. In this gate's reshaped residual the column span has rank ≤u−1, since it is in c⊗rowspan(U−U_1). The Frobenius norm is at most

    ||c||₂ · (Σ_{f=(i,j)} ||(U−U_1)_i||² ||V_j||²)^(1/2)
        ≤ ||c||₂ ||U−U_1||_F ||V||_F ≤ λ sqrt(1−s²).

The first square norm is exact; the next inequality follows from the mask being a simple subset of all physical pairs. Hence the matrix nuclear norm residual is at most sqrt(u−1) λ sqrt(1−s²). Since the total exact reshape is I, its residual from a rank ≤R matrix has matrix nuclear norm at least (n−R)_+ (Eckart–Young–Mirsky, or trace against the orthogonal projection onto a right kernel of that matrix). Summing and using the upper semicircle Jensen inequality with weights λ,

    (n−R)_+ ≤ sqrt(u−1) Σ_g λ sqrt(1−s_g²)
              ≤ sqrt(u−1) sqrt(S²−(Σ_g λ s_g)²)
              = sqrt(u−1) sqrt(S²−n²).

All matrices here are exact coefficient arrays and all norm inequalities are complex-valid. When u=1 the residual vanishes, proving R≥n directly.

## 2. Equality structure, weighted edges and approximate identities

At S=n, every gate's dual contraction must attain λ. Equality in the scalar inequalities

    (Σ_{f=(i,j)} |u_i^T v_j|²)^(1/2)
       ≤ (Σ_f ||u_i||² ||v_j||²)^(1/2) ≤ ||U||_F||V||_F

requires that the two nonzero row supports have their **entire** Cartesian product in the actual mask, and that on this complete rectangle all row factors share one lane direction on the left and its dual/conjugate on the right. Equality with c then fixes it to the projected product vector up to its compatible phase/scale. In particular no nonlocal full-lane gate can be present in a nuclear-optimal formula; both orientations of the counting reshape give R≥n. This is stronger than saying the particular classical decomposition is optimal.

For nonzero complex or real output weights ω_f, replace T by weighted selected outputs but take the dual unit tensor T_phase with coefficient ω_f/|ω_f|. Let n₀=w Σ_f |ω_f| and κ_R be the sum of the smallest (n−R)_+ members of the multiset consisting of w copies of |ω_f| per edge. Scalar contraction is n₀; the identity reshape becomes diagonal with those diagonal entries ω_f. The matrix nuclear residual lower bound is κ_R by Eckart–Young–Mirsky, so

    S² ≥ n₀² + κ_R²/(u−1).

This works without any assumptions on signs/phases and makes a small-magnitude omitted output proportionally cheap in the bound.

For an approximate decomposition T̃ of the **unweighted** T with coefficient Frobenius error ≤ε, the reshape is an entry selection with no duplications, so its Frobenius error is also ≤ε. If n−R=k>0, test its residual against a rank k orthogonal projection onto any k-dimensional subspace of the approximant's right kernel. The low-rank approximation contributes zero trace; the target identity contributes k; coefficient discrepancy contributes at most √k ε by Cauchy–Schwarz. Also Re〈T,T̃〉≥n−√n ε. Reuse the per-gate bound above and conclude, for k=(n−R)_+,

    S² ≥ (n−√n ε)_+² + (k−√k ε)_+²/(u−1).

The estimate allows errors on and off the mask, uses no approximate-rank decision, and does not call this growth factor a measured floating-point loss.

## 3. Consequence for the wide signed tape and matched prior

On a good matching of size K, each private signed-tape gate from C892/the dense tile proof has exactly `1+(w−1)(√K−1)` distinct unit-magnitude coefficients in each factor. Its paired product appears with coefficient −1 only at its own output. Therefore the private gates **alone** contribute

    S_private=E_good [1+(w−1)(√K−1)].

Other bank/shared terms only add to this growth accounting (so long as one evaluates the reported expression itself, before any algebraic re-synthesis). Shared circuit inputs/outputs through thin specialized linear maps do not change the final expansion's factor norms. In the widest signed families with √K≥w this is already Ω(Ew²) for growing w; exact all-ring work claims never asserted a floating-point solution with small growth. This supplies a new optimization metric separate from the rank-only comparisons; the intrinsic (1) is much smaller than the growth cost of these particular tapes and does not prove all accelerated tapes are this unstable.

Prior primary sources: [Dai–Lim, Numerical stability and tensor nuclear norm](https://arxiv.org/abs/2207.08769) defines the growth proxy and computes it for classical, Strassen and Winograd matrix multiplication; [Friedland–Lim, Nuclear norm of higher-order tensors](https://statistics.uchicago.edu/~lekheng/work/nuclear.pdf) develops nuclear and spectral norms and treats dense matrix multiplication. The dense nuclear optimum and ordinary term count alone do not prove (1); the reduction uses the separate edge-labeled identity matrix and rank-one approximation of **one physical input's vertex×lane factor**, not simply ordinary flattening of the entire tensor. I have not established absolute literature priority for this quantitative inequality or computed a matching growth-optimal rank-minimizing scheme. No change to numerical representation or unrestricted rank bound is claimed.
