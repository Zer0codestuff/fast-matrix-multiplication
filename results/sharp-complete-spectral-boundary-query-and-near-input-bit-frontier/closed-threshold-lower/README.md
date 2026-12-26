# The equality case of the sharp outer spectral-band query threshold

26 December 2026. **Exact replay accompanies the proof.** This short improvement completes rather than replaces two preceding independent proofs. The positive theorem [3e032c50...19e2](../polar-filter-foundation/README.md) handles every FIXED c<2; the lower [e9a4f9b2...5e41](../nonnormal-lower/README.md) handles c>2. We close EXACT equality c=2 by a half-step rotation of the latter hard distribution. Thus, for fixed small positive accuracy epsilon and uniformly bounded eigenbasis condition K>1, the frontier between logarithmic-n and polynomial-n one-sided matvec access to every label of depth at most c epsilon times the spectral radius is exactly **c<2 versus c>=2**, under the same full-spectrum soundness convention. It is not a two-sided Hausdorff approximation to exactly the truncated band with no tolerance for labels just below threshold. Normal matrices have a different full-spectrum support frontier in [764553f2...5310](../normal-complete-support/README.md).

Fresh current arXiv/GitHub/2025–26 search revalidated the Amsel workshop 2602.05394v3 §3.5 Problem3.9 (stronger variant asks all near-largest labels) and the separate Nov27 Chen–Epperly–Mahoney–Meyer–Urschel polynomial-angle problem, not an already-solved support-band transition. This companion is a sharpened endpoint of the genuinely new unified query theorem; the rotation is elementary and no standalone novelty is claimed. No finite-bit output claim or ordinary MM exponent is involved in this lemma.

## 1. Rotated outer nodes preserve the full moment comparison

Use exactly the A-only oracle, conjugation-invariant Gaussian moment-bank simulation, two-node S=[[1,gamma],[0,1]] background, independent Wishart shift comparison, and independent large scalar subtraction bank of [e9a4f9b2...5e41](../nonnormal-lower/README.md). For any allowed query budget q>=1 put p=2q+1. Change only the p distinct outer labels to

    z_j=exp(i(2j+1)pi/p), j=0,...,p-1,

the roots of z^p=-1. Choose r=1-2epsilon real, for 0<epsilon<1/8. Define

    alpha_j=(1/p)(1+sum_(a=1..q) r^a (z_j^a+z_j^-a)).

These alpha_j are real. The finite roots satisfy sum_j z_j^k=0 for 0<|k|<p and equal p for k=0. All products used in the original moment formulas have powers of absolute degree <=2q<p, so the changed nodes preserve

    sum_j alpha_j z_j^b = r^b (0<=b<=q),
    sum_j alpha_j^2=(1+2 sum_(a=1..q)r^(2a))/p <= C/(p(1-r)),
    sum_(j,l) alpha_j alpha_l conj(z_j)^a z_l^b=r^(a+b) (0<=a,b<=q).

There is no use of a pth moment. In the background choose z_0 to be the actual first rotated node exp(i pi/p); its independent large scalar bank and the extra scalar z_0 in experiment 0 absorb the same subtraction, exactly as before. Every identity in the physical/eigen-coordinate Wishart translation and the bound on squared nuclear norms depends only on these three identities, |z_j|=1, and the same ordinary size of the two-node similarity. The exact law-comparison conclusion is unchanged:

    TV(transcript0,transcript1) <= C(q+1)/(gamma (1-r) sqrt(n)),

whenever n>=C'(q+1)^3. All matrices remain invertible and diagonalizable with spectral radius exactly 1, all label moduli in [1/2,1], eigenbasis condition <=(1+gamma)^2 and input condition <=2(1+gamma)^4.

## 2. Strict distinguishability survives AT equality

No z_j equals 1, because z_j^p=-1. Every z_j therefore satisfies

    |z_j-r|^2=(1-r)^2+2r(1-Re(z_j)) > (1-r)^2 = (2epsilon)^2.

All finite nodes have a strictly positive margin, possibly shrinking with q. This suffices in the EXACT query model with free offline arithmetic. At c=2 the hidden r belongs to the required closed outer band. A valid report for its epsilon neighborhood in experiment 1 cannot be sound in experiment 0: the epsilon balls around r and around EVERY genuine experiment-0 label are disjoint by the strict triangle inequality. The success event that any report is within epsilon of r therefore distinguishes the experiments with probability >=2/3 if each algorithm succeeds >=2/3. TV must be at least 1/3. The displayed upper bound implies, as in the original proof,

    Q >= c_const min(n^(1/3), gamma epsilon sqrt(n)),

with the usual trivial one-query fallback for a small right side. The statement extends to every c>=2, because the exact same hidden r is included in every wider band. In particular with any fixed gamma>0 and fixed epsilon>0 the lower is polynomial in n. This extension also avoids requiring c epsilon<=1/2 for the wider band: r remains the fixed 1-2epsilon.

The rotated root set is conjugation-closed: conjugate(z_j)=z_(p-1-j). Realification as in the original §4 therefore keeps the same support. For odd real dimension, pad by one common scalar **-1**, which is an ACTUAL rotated node since p is odd (j=(p-1)/2). Do NOT pad by +1, which would spoil the strict separation. The shared independent Gaussian row preserves the Gram law comparison, exactly as in the original realification. Real-input query lower follows with constant conversion. No lower for A* access is claimed.

This completes the sharp factor-two threshold, including its endpoint, for the fixed-c regimes. It does not characterize the crossover when c approaches two with n. The 3e032 upper has polynomial dependence on 1/epsilon with exponent depending on the fixed c<2; no uniform near-critical degree or finite-bit precision theorem. The exact assertions below use cyclotomic arithmetic at odd prime p, with literal rotated node products, moment sums, Gram-slot identities, algebraic support exclusion and odd-dimensional padding; they are tests, not a substitute for proof.
