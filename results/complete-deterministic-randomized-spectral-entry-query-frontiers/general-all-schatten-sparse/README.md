# Complete rectangular Schatten-scaled deterministic spectral approximation query frontier

For bounded real or complex m-by-n matrices, 1≤m≤n, every real p∈[1,∞], and 0<ε≤1/8, the deterministic entry-query complexity of the guarantee

    ||A−Ahat||₂ ≤ ε max(√(mn), ||A||_{S_p})

is exactly, up to absolute constants independent of p,

    Q_p(m,n,ε) = min(mn, n m^{2−2/p} ε^{−4/p})                   (0)

(with 1/p=0 at infinity). The upper is a fixed nonnegative Hadamard mask, giving literal sparse output and O(Q_p) application arithmetic after input-independent mask preparation (not a claim of polynomial-time uniform mask preparation). The lower holds for arbitrary adaptive deterministic entry queries, even if they only estimate the top singular value, and even for binary input. For square real symmetric/complex Hermitian input the upper preserves symmetry and the lower remains valid, even on real symmetric binary input, after absolute constant changes. p≥2 simply gives mn. No assumption of spectral gap, rank, signs, or conditioning. No measured hardware speed, finite-word or ordinary MM exponent claim.

For p=1 and square matrices this includes both answers to the explicit ITCS 2024 general-matrix query question in §4.2 of Bhattacharjee–Dexter–Musco–Ray–Sachdeva–Woodruff [Universal Matrix Sparsifiers and Fast Deterministic Algorithms for Linear Algebra, arXiv:2305.05826v3](https://arxiv.org/html/2305.05826v3): old adaptive lower Ω(n/ε²), nonadaptive lower Ω(n/ε⁴), universal sparse-mask upper O(n log⁴(1/ε)/ε⁴). Our [general completion proof](../general-completion/README.md) established the adaptive lower and log-free arbitrary-form upper using the exponential tent Fourier kernel; the [nonnegative weighted-mask companion](../general-nuclear-weighted-mask/README.md) extended the tent residual to literal nonnegative weighted mask output. We combine that new argument with a second Fourier bound and Schatten interpolation, and extend to arbitrary rectangular dimensions and every p≥1 with uniform constants. The preceding proofs are included separately. Existing graph existence input is Zhu [On the Second Eigenvalue of Random Bipartite Biregular Graphs, arXiv:2005.08103](https://arxiv.org/pdf/2005.08103), Corollary 1.2 and succeeding paragraph combining Tikhomirov–Youssef: simple regular digraph/biadjacency second singular value O(√d) across 1≤d≤N/2. This theorem concerns only input-independent masks. The 2025–26 direct prior gate on deterministic spectral approximation by entry queries, general Schatten-normalized error and universal masks found no equal-scope answer; the 2024 tight eigenvalue sampling result 2411.03227 and Dec2026 deterministic weak regularity result do not address this model.

## 1. Full adaptive rectangular lower

First assume m≥64, 1/√m≤ε≤1/8, 1≤p≤2. Run the algorithm on zero. Let Q be its set of q distinct queried entries. Select r=ceil(16ε²m) rows T of smallest queried counts. Then r≤17ε²m and the physical queried-mask M restricted to T has h≤rq/m ones. Let U=1_{T×[n]}, A=U−M. A is bounded binary and identically zero at every probed location, hence has the same adaptive transcript and answer. Unit uniform vectors on T and [n] yield
    ||A||₂ ≥ √(rn)(1−q/(mn)).
Since rank(M)≤r and ||M||F²=h, Schatten Hölder (or the scalar power mean) gives
    ||A||p ≤ √(rn)+r^{1/p−1/2}√h ≤ √(rn)+r^{1/p}√(q/m).
If q<c min(mn, n m^{2−2/p} ε^{−4/p}), c=2^{−16}, then the latter is at most
    (√17 ε+17^{1/p}√c)√(mn) < √(mn)
whereas the spectral norm is >2 ε√(mn). Thus the intervals of admissible scalar answers for zero and A are disjoint. A matrix guarantee implies a scalar estimate (free postprocessing in query complexity). For ε<1/√m use monotonicity at its boundary, where (0) saturates. For m<64, q<n/2 leaves at least n/2 entirely unprobed columns, and the rank-one binary all-ones matrix on these columns and all rows is indistinguishable from zero, its spectral norm >2ε√(mn). This gives Ω(n)=Ω(Q_p) after an absolute constant reduction. For p≥2, ||A||p≤||A||F≤√(mn), and the all-zero transcript versus the complete all-ones matrix with exactly the queried positions removed gives spectral norm at least √(mn)(1−q/(mn)) and the Ω(mn) lower directly.

For the square symmetric binary subclass, use the rectangular square lower at m0=floor(n/2), accuracy 3ε for ε≤1/24, and the dilation in opposite off-diagonal blocks (zero remaining coordinate). Its spectral norm is unchanged, and Schatten-p norm multiplies by 2^{1/p}≤2, so the two accuracy intervals remain disjoint because n≤3m0. Each actual symmetric query maps to at most one query to the rectangular input. Absolute constants in (0) change by bounded factors uniformly in p. For ε>1/24 the order Ω(n^{3−2/p}) is still needed, not merely Ω(n) when p>1. Use monotonicity from ε=1/24 only in its valid direction for lower accuracy; instead run the same rectangular proof with a bigger promised hard block. For ε in (1/24,1/8], choose T of r=m0 least-count rows (all rows), and A=J−M on m0×m0; its dilation has ||.||₂≥m0(1−q/m0²), ||.||p≤2^{1/p}[m0 + m0^{1/p}√(q/m0)]. If q≤c m0^{3−2/p}, this is at most 2(1+√c)m0. Thus the sum of permitted zero and A errors ≤ε[n+max(n,2(1+√c)m0)]≤(1+o(1))4ε m0 for n→∞, strictly below m0(1−c). Explicitly n≤3m0 gives upper≤6ε m0≤.75m0 for m0≥1, since 2(1+√c)≤3. The lower is ≥(1−c)m0, including p≥2 by Frobenius. Bounded small n require one query and can absorb constants. This establishes the full symmetric scope, without claiming every binary witness is PSD.

## 2. Bounded-amplitude masks of every rectangle

Classically there is an M-by-M zero-one matrix G with all row/column sums d, and ||G−(d/M)J||₂≤C₀√d, for every integer 1≤d≤M/2. The stated direct primary regular-graph result supplies a universal C₀ for all sufficiently large M (finite small M increase the absolute constant). It is existence for simple graphs, which is essential to the amplitude bound. A deterministic exact finite precomputation can enumerate all zero-one banks of the chosen row/column sums and test the rational matrix spectral bound by positive semidefinite inertia/Cholesky, until a witness is found. Choose an absolute known integer upper constant C₀≥1 (a nonuniform fixed universal constant suffices as well); this does not assert efficient construction.

Take M,N the least powers of two ≥m,n; M≤N<2n, and N/M is integral. Form S_big by concatenating N/M copies of (M/d)G, and restrict to the actual first m rows and n columns to get S. Then S≥0 entrywise, its support size ≤Nd≤2nd, its max entry ≤2m/d, and for E=J−S,
    ||E||₂ ≤ (M/√d) C₀ √(N/M) ≤ 2 C₀ √(mn/d).
Thus for given δ>0 choose d=ceil(4C₀²/δ²) whenever d≤M/2; otherwise read the entire matrix. In the nontrivial case
    ||E||₂≤δ√(mn), max S≤2mδ², and mδ²≥1.                    (1)
The last follows from d≤M/2≤m and d≥4C₀²/δ². In fact the max-entry bound is conservative. For square Hermitian/symmetric output replace S by (S+Sᵀ)/2, preserving (1) and at most doubling support. The repeated rectangular banks need not be independent.

## 3. Two exact Fourier estimates for the physical Schur products

Let H=√(mn), and x∈C^m,y∈C^n be arbitrary unit vectors (the real case is included). For L>0 set u_ij=|x_i y_j*|, a_ij=phase(x_i y_j*) (zero if the product is zero), and
    B_ij = a_ij L exp(−|log(u_ij/L)|)
on nonzero products, zero otherwise. Call B0=|B| entrywise and R=u−B0≥0 entrywise. Then B0≤u and B=xy* wherever u≤L. Also
    Σ R_ij≤1/L, ||R||_*≤1+L H.                              (2)
Indeed on u>L, R≤u≤u²/L, and Σ u²=1. The absolute-value outer product u has rank one and nuclear norm 1. The identity
    exp(−c|s|)=∫_R exp(its)c/[π(c²+t²)]dt, c>0
implies ||B0||_*≤LH by representing it as an average of rank-one outer products with left/right coordinate magnitudes at most 1 (zero on vanishing coordinates) and scalar final phase; their nuclear norm≤√m√n. This proves (2). The same formula c=1, with phases a_ij factored into left and right diagonal contractions, gives
    ||E∘B||₂≤L||E||₂≤LδH.                                   (3)
Crucially c=2 gives the nuclear bound for the ENTRYWISE square (not the matrix square)
    ||B0^{∘2}||_*≤L²H, Σ (B0_ij)²≤1.
Consequently
    Σ S_ij (B0_ij)² ≤ 1 + δ L² H².                          (4)
This follows by S=J−E and operator-nuclear duality; S is nonnegative. Now (J−S)_ij²≤2+2 S∞ S_ij pointwise. Combining (1),(4) yields
    ||E∘B||F² ≤ 2 + 4mδ²(1+δ L² H²).                      (5)
No individual spectral eigenvectors of the input A are used, and no numerical Fourier quadrature is performed.

## 4. Full all-p interpolation and sharp sparse output

Take 1≤p≤2, ε≥m^{-1/2} (otherwise read all), c0=2^{-14},
    δ = c0 ε^{2/p} m^{1/p−1}, L=8/(εH).
Because δ/ε²=c0 (m ε²)^{−(1−1/p)}≤c0, we have δL²H²≤64c0≤1/256 and mδ²≥1 whenever the mask is used. Equation (5) gives ||E∘B||F≤3δ√m, or conservatively 5δ√m. Set p'=p/(p−1), interpreted as infinity for p=1, and θ=2/p−1∈[0,1]. Schatten interpolation (scalar Hölder on the singular values) between (3) and (5) implies
    ||E∘B||_{p'} ≤ (δ LH)^θ (5δ√m)^{1−θ}
                  ≤ 8 δ m^{1−1/p} ε^{1−2/p}
                  =8 c0 ε.                                (6)
The main part of the bilinear error has absolute value |<A,E∘B>|≤8c0 ε||A||p. For the residual, since |A_ij|≤1 and S≥0 entrywise,
    |<A,E∘(xy*−B)>| ≤ Σ (1+S_ij)R_ij
       = <2J−E,R>
       ≤ 2/L + δH(1+LH)
       ≤ εH(1/4+9c0).                                      (7)
Thus (6),(7) prove ||A−S∘A||₂≤ε max(H,||A||p), with room in the constants. The output is the literal queried entries multiplied by S, no completion optimization needed. The chosen d costs O(δ^{-2})=O(m^{2−2/p} ε^{−4/p}), with constant independent p. If d>M/2 then mn is itself at most a fixed absolute factor times (0), since d is bounded above by a universal constant times δ^{-2}. If ε<m^{-1/2} the formula already saturates. For p≥2 just use exact full output. This proves (0).

In the special p=1 case no max-entry control of S is needed (the main term uses (3), not (5)); a nonnegative weighted BSS Laplacian mask nI−L_G/(1+δ0) gives a polynomial-time deterministic preprocessing route in square dimension, as in the earlier companion. In this all-p extension we use only a fixed regular-graph existence statement and exact finite search; the query count and subsequent sparse application are unconditional relative to that standard proved graph theorem.

## 5. Exact controls

The verifier uses actual rational signed/zero scalar tent entries and physical rectangular repeated regular masks, checks the two Fourier-induced nuclear estimates on rank-one algebraic controls without claiming to establish the continuous integral, the pointwise squared-mask bound, actual Schur products, tail and scalar error ledgers, literal low-query-row adversarial binary masks with nonempty correction counts, and the uniform p-dependent power inequalities at exact rational exponent cases. The theorem rests on the analytical proof, not sample tests; the exact checker does not prove the classical graph theorem or the Fourier identity.
