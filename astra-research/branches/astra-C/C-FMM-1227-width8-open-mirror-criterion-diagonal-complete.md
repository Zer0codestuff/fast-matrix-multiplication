# C1227. Complete exact obstruction to the open-margin diagonal center test

C1225 §3 gives a sufficient four→three merge test for two matched products from each half of a 13+13 width-eight tape. For two products in a single copy define d_A,d_B by primitive projective wedge valuations of their short and shared-long forms. For the identical mirror \(d_C=d_B\), the strict triangle margin is
\[
  \min(d_A+d_B,2d_B)>2P_i,\quad\text{for at least one of the two product poles }P_i .
\]
This test **never** holds for any choice of two products of the exact Alekseev–Smirnov width-four Thm 1 tape and any rational coordinate-diagonal native gauge that preserves positive error order. All 156 ordered pairs / 756 active minimum charts are ruled out by exact rational elimination. This supersedes the finite diagonal scout C1223, but remains only a barrier to the simple strict sufficient inequality, **not** to the four→three merge itself.

## Certificate derivation

Write \(\nu(a_i)=\alpha_i,\nu(b_i)=\beta_i,\nu(v_i)=\gamma_i\); then \(P_i=-\alpha_i-\beta_i-\gamma_i\). Also set \(A_{ij}=\nu(a_i\wedge a_j)\), \(B_{ij}=\nu(b_i\wedge b_j)\). The two strict requirements after clearing min terms are
\[
  B_{ij}+\alpha_i+\gamma_i-\beta_j>0,\quad
  A_{ij}+B_{ij}+\alpha_i+\beta_i+2\gamma_i-\alpha_j-\beta_j>0.
\]
If the short rays agree exactly, the second is automatic and omitted. No shared-long pair agrees exactly. Gauge weights on literal old coordinates are \(w(A_{ik})=\eta_i+\kappa_k,w(B_{kj})=-\kappa_k+\lambda_j,w(C_{ij})=-\eta_i-\lambda_j\). After three uniform shifts set \(\eta_4=\kappa_2=\lambda_2=0\). Every valuation is the minimum over a finite list of homogeneous linear forms in the five free weights and the ramification parameter. Before taking a wedge minimum, combine coefficients at the same pair/degree exactly, so canceled monomials never supply an artificial low bound. Similarly obtain all true error monomials after exact expansion of the 13-term tape and impose positive value on each. Enumerate minimizers for the only negative minima \(\alpha_j,\beta_j\); each strict inequality is then equivalent to requiring all sums of remaining positive-minimum candidates to satisfy the corresponding linear inequality.

Use homogeneous scaling (include the positive parameter exponent as the sixth variable) to change each strict right-hand zero into non-strict right-hand 1. This is feasible iff the original finite system is feasible. Eliminate exactly by Fourier–Motzkin, normalize repeated left forms, and retain only whether a right-hand constant is zero or strictly positive, again valid by common scaling. Each chart produces contradiction. Run `PYTHONDONTWRITEBYTECODE=1 python3 verify_C1227_width8_mirror_exact_diagonal_lp.py` from the directory; output witness counts and per-elimination cardinalities in `C-FMM-1227-WIDTH8-OPEN-MIRROR-DIAGONAL-LP-EXACT.json`.

## Independent diagonal copies do not circumvent this particular test

Assume the matched short pair is literally aligned over the Laurent field (or approximated strongly enough to preserve its projective separation \(d_A\)). For a tested matched product i denote its individual poles \(P_L,P_R\), and set \(x_L=d_B-P_L,\ x_R=d_C-P_R,\ y_L=d_A-P_L,\ y_R=d_A-P_R\). The asymmetric strict criterion \(D=\min(d_A+d_B,d_A+d_C,d_B+d_C)>P_L+P_R\) requires \(x_L+x_R>0,\ x_L+y_R>0,\ x_R+y_L>0\). The single-copy obstruction just verified says for each side \(x>0\) implies \(x+y\le0\). If both x values are positive, the two latter inequalities force simultaneously \(x_L>x_R\) and \(x_R>x_L\). If one x value is nonpositive, the other x must be positive, and its y is negative enough to violate an opposite inequality. This permits even independently chosen local pairs/gauges, but applies only to the same native diagonal tape and short-aligned strict criterion.

There is no exclusion for cancellation of the cross-error sum, simultaneous pair merges with compensating errors, varying non-diagonal flags, other approximants, or degenerations achieving full geometric width-eight border 25. Primary tape [Alekseev–Smirnov](https://www.mathnet.ru/eng/spm47), independent replay F748/C982. No publication.
