# Deterministic optimal Matrix Spencer via a fixed supporting plane

## Theorem and exact scope

Given n real symmetric m-by-m contractions A_i in operator norm, there is a deterministic polynomial-time algorithm returning signs with discrepancy at most

    2,000,000 sqrt(n)                              if m <= n,
    2,000,000 sqrt(n(1+log(2m/n)))                 if m > n.

The arithmetic model is precisely the exact-real scalar arithmetic, comparisons, square roots and counted exact symmetric eigendecomposition calls of Kathuria, [A Walk From Free Probability to Matrix Discrepancy I: Matrix Spencer](https://arxiv.org/abs/2609.18914v1), Definition 14.1. The conclusion depends on the analytic response, regularity and routine contracts in that unrefereed September 2026 preprint. The new proof is a deterministic compiler of those contracts, not an independent proof of their difficult analytic content. It removes all random draws, probabilistic acceptance tests and retries. The deterministic polynomial-time question with an explicit constant was raised in [Song–Zhang, arXiv:2609.15025](https://arxiv.org/abs/2609.15025v2), Section 2.2, p. 22, after their substantially faster randomized algorithms. This result is in Kathuria's stated model; it does not assert deterministic near-input time, ordinary field-only exact computation, or a bit-complexity result. It does not improve the prior randomized constants of Song–Zhang or claim a new existential discrepancy bound.

The randomized walk and numerical ellipsoid implementation are credited to Kathuria 2609.18914v1, especially Sections 8, 12, 14 and 15. The related deterministic paired-value selection in Kathuria's [Weaver/Kadison–Singer companion](https://arxiv.org/abs/2609.18913v1) is direct inspiration; the new part is the extra supporting-plane constraint in the Matrix Spencer covariance walk, which changes the pathwise potential ledger. The [August 2026 randomized partial-coloring approach](https://arxiv.org/abs/2608.28816) and [earlier deterministic matrix concentration work](https://arxiv.org/abs/2601.08111) are other relevant prior comparators; the latter's Frobenius-restricted O(sqrt(n)) assertion does not cover the full square problem. These are mathematical arithmetic-model statements for discrepancy, not an approximation or timing claim about hardware.

## 1. Imported deterministic contracts

Work with the original exact physical encoding, e.g. for real symmetric input use doubled signed blocks diag(A_i,-A_i), of dimension D=2m, denoted B_i. Thus H(x)=sum x_i B_i with lambda_max(H(x)) exactly the original two-sided norm. Initially x=0. Retain the indices alive at the beginning of each epoch; let their count be l, and start its coefficient covariance C=I_l. Prior frozen labels remain in H but do not participate in movements. Write f(H)=E(H,0), using the square or rectangular regularizer specified in Kathuria Sections 2, 8 and 12; keep the chosen profile fixed throughout.

The source potential has density form

    E(H,C) = max_{S >= 0, Tr S=1} [Tr(HS)+2F(S,eta_C(S))+r(S)],

where F>=0 is the fidelity and eta_C(S)=sum C_ij B_i S B_j on the epoch's retained coefficients. The exact profile uses the source square-root regularizer or rectangular Tsallis-power plus square-root ridge. We need the following properties, all as in the direct preprint:

* lambda_max(H)<=f(H), f(H)<=E(H,C)<=f(H)+2 sqrt(l) for 0<=C<=I_l. E decreases when covariance is decreased, and is 1-Lipschitz in the center in operator norm. These are (8.4) and (12.2).
* On the prepared covariance's range the derivative Gamma=D_C E is positive semidefinite and bounded by t_l I, t_l=4096/sqrt(l). The center response matrix J is positive semidefinite and Tr(C J)<=B sqrt(l), with B=770 for m<=n (Theorem 7.5); the rectangular choice B=B_n>=2 from Proposition 12.1 gives (B+1)sqrt(n)<=195 W, W=sqrt(n(1+log(2m/n))), uniformly over all epoch sizes. Here J is one half of the center Hessian on coefficient directions, not an unoptimized-density derivative.
* Prepare is deterministic (Section 15.1). It holds H unchanged, deletes small covariance eigenvalues (cumulative discarded trace at most l/1024), and makes paid rank-one trace withdrawals alpha_l, each decreasing E by at least t_l alpha_l/2. It returns with either excessive preparation loss or the derivative cap satisfied. At any prepared movement all positive covariance eigenvalues are at least 2 delta. The trace-loss and cleanup accounting is that of Lemmas 8.5 and 15.1–15.2.
* The numerical recipe in Section 8.2, Section 15 and Appendix A gives a step h>0, a fourth directional derivative bound M4, margin a0=1/(16384 n), and horizon tau=1/(B+1)<=1/3. In particular h<=a0/(2 sqrt(n)), h<=1/2, h^2<=tau/2, and M4 h^2<=2^-40. Covariance cutoff delta=2^-13; paid cut alpha_l=min(delta/2,t_l/(2 M_C)), where M_C is the preparation second-derivative bound. All reciprocals necessary for the work estimate are polynomially bounded in n+D. On a curve E(H+u B(xi), C-u^2 Q) with |u|<=h, legal directions in ran(C), Q<=C, and ||xi||^2=Tr Q<=n, the uniform fourth derivative bound is M4 (Lemma 15.3 and Appendix A).
* Proposition 14.6 provides deterministic, actually primal-feasible density/lift reports to any objective gap nu>0, with polynomial scalar/EVD work in the input dimensions and log(2+B_obj+1/nu). Its convex body and objective bounds apply to singular covariance, including C=0. Lemma 8.3 provides the legal projection by linear equations in an orthonormal spectral basis; an additional exact homogeneous equation can plainly be included in this linear algebra.

Only these deterministic contracts are used, not Lemmas 8.6–8.7 on stochastic acceptance.

## 2. New epoch: preserve a support plane, choose the actual minimum

At the initial center H_* of an epoch with l>=32 live labels, call the deterministic source-free value solver with objective gap nu=1/100. Let S_0 be its feasible density. It is an approximate optimizer, but all subsequent reasoning uses the actual affine minorant

    L(H)=Tr(H S_0)+r(S_0).

Indeed L(H)<=f(H) at every H and L(H_*)>=f(H_*)-nu: the feasible lifted primal value at C=0 cannot exceed the density objective. The regularizer value need not be explicitly computed to form a movement equation. Keep S_0 fixed for the epoch, define g_i=Tr(S_0 B_i) on its l labels, and use the nonnegative excess Psi=E(H,C)-L(H). Initially Psi<=2 sqrt(l)+nu. Also |g_i|<=1.

Let a count paid covariance loss, u count discarded small eigenvalue trace, v count movement withdrawals, and T the movement clock. The exact ledger is

    Tr C+a+u+v=l,   u<=l/1024,   v<=l T,   T<=tau.

After preparation, before a movement, stop for loss d=a+u>l/64, or at least l/64 new frozen signs, or if T+h^2>tau. Otherwise restrict the high covariance spectral space U=ran 1_[1/2,1](C) by zero intersection with all newly frozen coefficient coordinates and BOTH equations

    x^T xi=0,     g^T xi=0.

Here x is the current coefficient point restricted to the epoch labels. Denote the intersection W, k=dim W, and Q=P_W/2. Since 0<=C<=I and its rank is at most l, this yields Q<=C, and

    Tr Q >= (2 Tr C-l-l/64-2)/2
         >= (l(1-2 tau-3/64)-2)/2 >= l/16

for l>=32 and tau<=1/3. The supporting-plane equation costs just one extra dimension relative to the source. It does not alter C itself. The absolute bound follows at l=32 and improves thereafter.

For any orthonormal basis u_1,...,u_k of W enumerate the 2k candidate vectors

    xi_(j,+/-) = +/- sqrt(k/2) u_j.

Every candidate is legal, has squared length Tr Q=k/2, obeys the two equations, and keeps x+h xi in the cube: live coordinates are farther than a0 from a face at the start of a movement and h ||xi||<=a0/2. The single NEXT covariance C'=C-h^2 Q is identical for all candidates, preserves the range, and dominates (1-h^2)C. The source's fixed-support regularity hypotheses continue to hold along the whole signed curve (positive retained eigenvalues >=(1-h^2)2 delta).

Here is the only average in the algorithm's analysis. The uniform finite list has first moment zero and second moment Q. For e_xi(t)=E(H+t B(xi), C-t^2 Q), the first and third Taylor terms cancel between signed candidates. The actual center response identities of Lemma 8.4 give e_xi''(0)=2 J[xi,xi]-2 Tr(Gamma Q). Averaging the second-order terms and bounding the fourth-order remainder gives

    avg E(H+h B(xi),C') - E(H,C)
       <= h^2 Tr(Q(J-Gamma)) + M4 h^4/24
       <= h^2 B sqrt(l) + M4 h^4/24.

The final inequality uses Q<=C, J>=0 and Gamma>=0. This computation applies to ANY legal W, in particular the extra plane intersection. No expectation of an actual random path is needed.

Compute all 2k candidate values using Proposition 14.6 to gap rho=h^2 2^-40. Choose the candidate whose reported feasible value is smallest, deterministically breaking ties by index. The actual value is at most the true finite-list minimum plus rho (even 2 rho allows two-sided reports). Consequently its actual change in E is at most h^2 (B+1) sqrt(l).

Most importantly, L(H+h B(xi))=L(H) identically, since g^T xi=0. Therefore the exact change in Psi has the SAME upper bound. Commit this candidate, update C=C', T+=h^2, v+=h^2 Tr Q, and round each coordinate within a0 of a cube face to that face. Radial orthogonality makes the squared Euclidean norm gain exactly h^2 Tr Q before rounding; rounding only increases this norm and never moves a previously frozen sign. The total within-epoch absolute coordinate change due to rounding is bounded by a0 l. E and L each have center Lipschitz constant at most one with respect to the coefficient l1 norm. Thus the extra increase of Psi caused by rounding is at most twice that coordinate change.

## 3. New deterministic nonnegative potential ledger

Use the single nonnegative ledger

    Z = Psi + (2048/sqrt(l)) a.

Each paid preparation withdrawal leaves Z nonincreasing because H and L are fixed and the decrease of E pays exactly the increase of the second term. Cleanup also leaves Z nonincreasing. Each deterministic movement increases Z by at most h^2 (B+1) sqrt(l) before rounding. The previous section's rounding debit is summable. At every prefix of the epoch, including a partially completed preparation, one therefore has

    Z <= 2 sqrt(l)+nu+(B+1)sqrt(l) T+2 a0 l
      <= 3 sqrt(l)+1/100+2 a0 l
      < 4 sqrt(l).

If total preparation loss ever exceeded l/64 then a > l/64-l/1024=15l/1024 and Z>30 sqrt(l), impossible. Therefore the preparation-loss abort cannot happen. The lower bound on Tr Q proved above is valid inductively prior to every movement. There is no acceptance filter and no restart. Every epoch terminates either with at least l/64 newly frozen labels or with T>tau-h^2>=tau/2.

At the endpoint E_end=L(H_end)+Psi_end. Since motions were exactly parallel to the fixed supporting plane and total rounding norm is <=a0 l,

    E_end <= L(H_*)+a0 l+4 sqrt(l) <= E_start+5 sqrt(l).

Reset C to the identity on the still-live labels only, retaining the actual full physical center (including all frozen contributions). The reset costs at most 2 sqrt(l) by the first imported bounds. Each epoch including reset therefore increases E by at most 7 sqrt(l). This is the deterministic replacement for both the random excess and the random supporting-plane drift in the original acceptance analysis.

## 4. Complete signing and complexity

The geometric phase accounting is that of Lemma 8.8, with the smaller deterministic epoch cost. Suppose k0 live labels remain at a phase boundary. Until the count halves, any epoch has l>k0/2. Each freeze-ended epoch fixes at least l/64>k0/128 labels. Otherwise the epoch adds squared coordinate norm at least l tau/32>k0 tau/64. Restrict this norm to the k0 phase-start labels: the squared norm is nondecreasing and never exceeds k0. Hence K=ceil(64(B+1)+129) epochs suffice to halve the count. If fewer than 32 labels remain, round them to signs and remove their covariance; the additional center norm is at most 64.

Summing the epoch costs geometrically, the final two-sided discrepancy, which is at most E at the terminal covariance zero, is no more than

    E(0,I_n) + 4(7 K + 64) sqrt(n).

For m<=n the source has E(0,I_n)<=5 sqrt(n), B=770, K=49473. This coefficient is below 2,000,000. In the rectangular case E(0,I_n)<=36 W and (B+1)sqrt(n)<=195 W; K<=152(B+1) as in Corollary 12.2. The coefficient is bounded by 36+4*7*152*195+256<2,000,000. Empty cases are trivial.

All work is deterministic in the stated exact-real-EVD model. The number of phases and epochs is polynomial as above; every epoch has <=floor(tau/h^2) movement calls and at most one extra preparation call, and preparation caps and paid withdrawals have the original polynomial ledger (Theorem 15.5). The additional plane requires only n density pairings and one extra homogeneous linear equation per projection. Each movement evaluates <=2n actual candidate states. The requested reciprocal gap 1/rho=2^40 h^-2 is polynomial, so every deterministic SDP call is covered by Proposition 14.6. There is one extra source-free solve per epoch. This counts the full actions on the explicit original matrices and covariance, not just an oracle step budget. No inference about bit precision of exact EVDs is made.

## 5. Reproduction

The exact rational verifier independently reconstructs actual symmetric atom matrices, density pairings, two simultaneous movement constraints, rotated orthonormal banks, common candidate covariance, signed-list moments, finite Taylor cancellation, feasible value comparison with bounded reporting errors, radial and preparation ledger, the worst-case dimension and phase numerical constants. These are checks on the compiler; they do not prove or numerically validate the source analytic response theorem. The mathematical guarantee uses Sections 1–4 and the named source contracts.
