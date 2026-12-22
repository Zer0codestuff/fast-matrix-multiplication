# Shared growth of matching tapes: a sharp cubic barrier without positivity

Internal real/complex theorem, distinct from the PSD-private growth note. Consider k disjoint matched position pairs, with width w. Output i must have its w×w own-position numerical coefficient block equal to I_w. It has at most p_i private paired products (used just by this output), d available shared products, and arbitrary other products whose sum contributes zero to every **own** diagonal block. We do not require positivity, symmetry, any cancellation model on other blocks, or any finite algorithm that computes the crossing bank. Write `q_i=(w−p_i)_+`. For the shared products define per-output absolute coefficient growth as

    H_i = Σ_{g shared} |c_{ig}| · ||a_g||₁ · ||b_g||₁.

Then, summing only outputs with q_i>0,

    Σ_i q_i^(3/2)/sqrt(H_i) ≤ d,
    Σ_i H_i ≥ (Σ_i q_i)³/d².                                  (1)

When p_i=1 for all i, this is k³(w−1)³/d² shared growth; the uniform signed group tape **attains** both inequalities. If d/k→0, coefficient growth per output from the shared gates alone must diverge even at fixed w≥2. It is not possible to avoid this tax simply by replacing positive shared weights by signed or complex ones. A low-growth alternative would have to change the one-private/matching-diagonal architecture, or spend a constant shared budget per position. This is not a lower for fully general masked matrix multiplication, roundoff, or actual arithmetic work; the global architecture-independent growth law remains 9d2571c4… for an entire selected tensor.

## Elementary rank discount at one coefficient block

For a finite matrix M, let `τ(M)=Σ_j min(σ_j(M),1)` on its singular values. It obeys

    τ(M) = inf_{M=X+Y} [rank(X)+||Y||_*],
    τ(M+N) ≤ τ(M)+τ(N).

The first identity is the matrix nuclear distance to each rank cap (Eckart–Young–Mirsky), then minimization over the cap r. For each r objective is `r+Σ_{j>r}σ_j(M)`; the minimum charges min(1,σ_j) term by term. The second follows using decomposition pairs, rank subadditivity and the nuclear norm triangle inequality. This elementary truncated norm avoids relying on any quasi-Banach Schatten statements for indefinite/complex inputs.

For shared g and position i put `h_ig=|c_ig| ||a_{g,i}||₂ ||b_{g,i}||₂`, where a,b are the two lane vectors at its own position. The corresponding diagonal block is a rank-one (or zero) matrix with its nonzero singular value h_ig, even for complex bilinear (not conjugated) input products. Apply τ to I_w written as the sum of own private and own shared blocks (the other terms sum to zero there). τ(I_w)=w and each private product costs at most 1; therefore for any 0<p≤1,

    q_i ≤ Σ_g min(1,h_ig) ≤ Σ_g h_ig^p.                        (2)

No local decomposition assumes an available same-position norm factorization or sign constraint. For example arbitrary vanishing own positions with many private products simply have q_i=0.

## Cubic shared-output debit by Hölder

Let g be shared. The two physical inputs in the matched batch use **pairwise disjoint positions** on each side, so `Σ_i ||a_{g,i}||₂ ≤ ||a_g||₁` and similarly on the right, with any additional physical variables harmless. For arbitrary output scaling z_i≥0, multiply (2) at p=1/3 by z_i^(1/3), and sum all i then g. Per gate Hölder on the three scalar sequences `z_i|c_ig|`, `||a_{g,i}||₂`, `||b_{g,i}||₂` bounds the sum by the cube root of the product of their sums. Over the d gates scalar concavity then yields

    Σ_i q_i z_i^(1/3) ≤ d^(2/3) (Σ_i z_i H_i)^(1/3).

Here output scaling is a weighting in the proof, not an operator change with a different private-rank allowance. If q_i>0 then H_i>0 by (2). Set x_i=(z_i H_i)^(1/3), and optimize over arbitrary x_i≥0 by ℓ₃–ℓ_{3/2} duality. Equivalently set `z_i=(q_i/H_i)^(3/2)` and cancel the common positive sum. This proves the harmonic-like first inequality; choosing all z_i=1 gives the second. Deleting any outputs with q_i=0 can only lower the weighted sum and requires no division by zero.

Sharpness for uniform signed groups: each lower lane's groups have size L, a shared product sums the respective L lane variables on each arm and is decoded with coefficient +1 on its L group members. At each position w−1 such groups decode. There are d=k(w−1)/L shared gates, and each H_i=(w−1)L². Both (1) inequalities are exact equalities. This asserts only shared coefficient growth; private and off-target banks may be much larger, and the separate PSD note bounds the former in that class. A factor whose variables are reused across several **different** matchings generally cannot be counted separately with the same d; the above requires the disjoint-position object stated, not arbitrary graph incidence.

## Other fixed coordinate norms and nonuniform diagonal weights

For p∈[1,2], let `S_p^shared=Σ_g ||c_g||_p||a_g||_p||b_g||_p`. Apply (2) with exponent p/3 and Hölder to the p-th powers of the three per-position sequences. Because the positions are disjoint, `Σ_i ||a_{g,i}||₂^p≤||a_g||_p^p` for p≤2, and similarly for b. Then

    S_p^shared ≥ (Σ_i q_i)^(3/p) · d^(1−3/p).

For p=2 at one private each and fixed w, shared Euclidean growth alone therefore grows relative to k at least as √(k/d); the uniform signed groups again attain the bound. This complements the whole-tensor Euclidean tradeoff, which does not assume any matching architecture.

If the desired own coefficient block is arbitrary fixed D_i rather than I_w, at any t>0 use `τ_t(M)=Σ_j min(σ_j(M)/t,1)`: take `q_i(t)=(τ_t(D_i)−p_i)_+` and replace h_ig by h_ig/t in (2). Equation (1) becomes `Σ_i q_i(t)^{3/2}/sqrt(H_i)≤d/sqrt(t)` and total shared growth ≥`t (Σ_i q_i(t))³/d²`. This covers weighted lanes, rectangular own blocks, and local approximate coefficient identities by using their actually computed diagonal blocks. An algorithm whose crossing correction ceases to sum to zero in those blocks must include its contribution in the growth audit rather than treating it as free.

Matched context: the PSD-private lower and the global absolute/nuclear growth proofs separately explain different costs. This lower uses the particular **one shared atom evaluated once across disjoint matching positions** model, not any named external numerical-stability predicate. The norms and coefficient interpretations follow [Ballard et al.](https://doi.org/10.1137/15M1032168) and [Dai–Lim](https://arxiv.org/abs/2207.08769); the proof uses only the ordinary nuclear best approximation identity and finite Hölder. No literature priority or actual-error lower bound is claimed.
