# D848 — With a fixed orthogonal re-chart, real adaptive central variance factor is 2

This enlarges D845's policy class in one precise way. First allow one **fixed physical orthogonal gauge of the DPS48 tape** (independent of input, so still the same exact tensor); then, at every recursive node, choose an input-dependent central orthogonal change before a fresh independent signed-permutation RandABC wrapper. Exact linear stages and the stated normal-range centered SR model are assumed. In this class the sharp Frobenius mean-square factor per fourfold level is now

| Allowed fixed re-chart and adaptive central changes | Best factor |
|---|---:|
| Real orthogonal | **2** |
| Both charts/changes dyadic orthogonal | **7/3** |

The real value is attained (and approximable with rational orthogonal controllers), using a particular fixed chart given by a dyadic Hadamard matrix. This is a true class enlargement over the **9/4** bound in D845, which fixed the original published chart. The dyadic value remains unchanged even with the added freedom. This does not claim optimality over arbitrary input-dependent triple gauges without the fresh uniformly signed wrapper, unrestricted gauge changes of the formula, nonorthogonal preconditioning, or other bilinear algorithms. The input-adaptive basis computations do not preserve the published linear count.

## Exact new invariant and the signed twirl

For the physical tape write (X_i=U_i^T U_i,Y_i=V_i V_i^T\), and (w_i=\|W_i\|_F²\). The extra invariant relative to a chosen central coordinate basis is

    Ω = Σ_i w_i Σ_j (X_i)_{jj}(Y_i)_{jj}.

Let (P,Q\) be the two trace-one central input Grams, (T=\operatorname{tr}(PQ)\) and (e=\sum_j P_{jj}Q_{jj}\) after the adaptive central change. Outer signed permutations average their second moments as in D846. The middle signed-permutation averaging then separates the symmetric traceless diagonal space (dimension 3) from the symmetric off-diagonal space (dimension 6). Explicitly, signs kill mixed diagonal-to-off-diagonal and cross-unequal-pair contributions; permutations give a common coefficient on off-diagonal unordered pairs, and the diagonal standard permutation representation on trace-zero vectors has scalar mean. Taking traces on these two spaces gives exactly

    f = Φ/256 + [(Ω−Φ/4)/48] (e−1/4) + [(Ψ−Ω)/96] (T−e).

This calculation requires the full physical signed wrapper after the adaptive choice, not arbitrary independently chosen sign masks or input/output permutations with a shared untracked dependency.

The published tape has Φ=512, Ψ=192, unchanged by all fixed orthogonal physical gauges. The exact polynomial

    Σ_i w_i (z^T X_i z)(z^T Y_i z)
      = 40 ‖z‖⁴ − 32 (z₀ z₃ − z₁ z₂)²

follows by coefficientwise rational arithmetic on the public U,V,W. Under a fixed central orthogonal chart (M_0\) the new Ω is the sum of this polynomial on its rows. Each row vectorizes a normalized 2×2 matrix with absolute determinant at most 1/2, so (128\le Ω\le160\). Axial charts attain 160. The dyadic odd-parity normalized Walsh Hadamard H′ from D844 has all four row determinants of magnitude 1/2 and attains **128**. Fixed orthogonal outer charts do not change X_i,Y_i or the weights and add no further freedom to Ω.

Write (\alpha=(Ω-128)/48\), (\gamma=(192-Ω)/96\). Both are nonnegative for every fixed orthogonal chart. In the 128 chart α=0 and \(f=2+(2/3)(T-e)\). At each node choose a real orthogonal M diagonalizing P before the fresh signed wrapper. Then (e=\operatorname{tr}(P Q)=T\), so the coefficient is **exactly 2 for every input Gram pair**, yielding the desired uniform upper geometric rate. The adaptive rule can be made scale-invariant by applying it only to the normalized central Gram, with fixed tie-breaking. Orthogonal rational matrices are dense (e.g. rational Cayley transforms and a rational reflection for the other component), so a fixed fine rational net gives an appropriate scale-invariant adaptive choice with factor arbitrarily close to 2 uniformly over trace-one Grams. Dense-rational does not mean dyadic and does not imply exact attainment by a finite palette.

For the real lower use the aligned rank-one central pair (P=Q=xx^T\) in each pure suffix of D845. Then T=1 and (1/4\le e\le1\). Both added terms \(\alpha(e-1/4)\) and \(\gamma(1-e)\) are nonnegative whatever the chart and adaptive M, so the pure-path squared gain of the fresh signed wrapper is at least 2 at every step. Exact Kronecker propagation and phase-averaged actual leaf SR give exponential lower rate (2^k\) for scale-invariant policies, just as in D845. In the centered abstract model with stipulated leaf variance exactly w²|z|², no phase argument or scale invariance is needed. This is a Frobenius variance factor, so the corresponding RMS factor is its square root.

## Dyadic rigidity still binds

By D845 any dyadic orthogonal 4×4 basis is a signed/reordered axis frame or one of the two Walsh frame types. Thus a fixed dyadic chart can give only Ω=160 or Ω=128. For the aligned central x=(1,1,0,0)/√2, *every* dyadic adaptive M still has e=1/2 and T=1. In either chart the displayed twirl gives exactly 7/3 on that input, so the same pure-power lower applies. The finite dyadic 24-cell policy of D844 attains the upper. Real adaptivity using the new chart is therefore strictly better in this scoped model, but still does not change arithmetic rank.

`verify_D848_central_chart_quartic.py` and its result JSON reproduce the central quartic and the endpoint witness exactly. The structural geometry of 4D dyadic frames (D845) and Hadamard signs is standard; the invariant Ω and its consequence for the checked stochastic iteration are the specific content.
