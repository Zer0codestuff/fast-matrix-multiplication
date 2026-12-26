# Fractional Schatten column selection and inverse-selection frontiers

**December 26, 2026.** Two complementary sharp results for selecting original rows or columns of a matrix. Both use exact principal-polynomial identities and fractional spectral potentials, combined with matching hard families. Classical Frobenius volume sampling, the Guruswami–Sinop relative-column bound, MSS interlacing and Gaussian Wishart identities are credited; no new ordinary matrix multiplication exponent is asserted.

## Main results

1. [Optimal fractional-Schatten column projections](column-projection/README.md). For target rank r, n input columns, fixed 0<p<=2 and relative norm error 1+epsilon, the smallest universal number of actual columns needed for their orthogonal projection is

       Theta_p(min(r epsilon^(-p/2), r^(2/(p+2)) n^(p/(p+2)))),

   including epsilon=0 by the finite-dimension branch. In the nuclear norm p=1 the wide-input rate is r/sqrt(epsilon), and the exact best-rank-r error can already be met with order r^(2/3)n^(1/3) columns. This is projection onto the selected (potentially larger than r) span, NOT a rank-r-constrained approximation. The proof uses the exact expected matrix Schur complement and balances its leading fractional error against tail mass selected, via Newton and Hölder. It includes matching explicit real rational block lower bounds and the complete all-shape worst-case projection power ratio for m selected columns:

       Theta_p(((m+1)/(m-r+1))^(p/2) (n-m)/(n-r)).

   A deterministic polynomial-bit algorithm is supplied for fixed rational p; exact-real existence for every fixed real p in (0,2]. The same projection error controls the corresponding fractional PSD Nystrom residual. The known Frobenius large-n result is explicitly credited; the changed exponent and finite-size frontier for fractional Schatten objectives are the central contributions.

2. [Sharp inverse-Schatten subset selection](inverse-selection/README.md). For a real n-by-r isometry, retaining m=r+ell rows, put R=min(r,n-r). The worst minimum nuclear norm of the inverse at exactly m=r is

       Theta(r-R+sqrt(nR) log(2+R)).

   The proof resolves the all-shape inverse-power minimax law for 0<p<=1, including square selection; for every p>1 up to spectral norm it gives matching orders throughout ell>=sqrt(R). The upper and lower profiles and remaining genuine near-square gap for p>1 are stated explicitly. A single selected basis attains the simultaneous spectral/Frobenius upper. A stronger [constructive companion](inverse-selection/CONSTRUCTIVE.md) makes these upper bounds deterministic polynomial-bit algorithms on ordinary rational input for fixed rational p, and extends fractional inverse trace risk selection to arbitrary PSD principal submatrices via the exact average polynomial's fractional root-sum comparator.

The real spectral GTZ conjecture and the p>1 near-square matching gap are not claimed solved. These are not arbitrary-data approximation-to-optimum algorithms for combinatorial NP-hard objectives, not rank-r-restricted column fitting, and not hardware benchmarks.

## Exact reproduction

Run `bash replay_all.sh` here. All three standard-library proof fixtures reproduce their recorded JSON byte-for-byte, with the original verifier/output/replay bytes. The exact controls illustrate identities and certified algebraic selection; the analytic inequalities, Gaussian bounds and asymptotic statements are proved in the documents, not inferred from finite experiments.
