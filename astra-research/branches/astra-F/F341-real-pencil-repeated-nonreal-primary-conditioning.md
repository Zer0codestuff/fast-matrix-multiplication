# F341 — Exact real conditioning phases for repeated nonreal primary blocks

Use Euclidean factor norms and tensor Frobenius bias as in F340. Suppose a fixed **real** regular two-slice pencil is put in form \((I_D,J)\). For each conjugate pair of nonreal eigenvalues \(\lambda,\bar\lambda\), suppose the Jordan blocks at \(\lambda\) **all have the same size** \(L_\lambda\ge1\); this size can differ across conjugate pairs. Let \(m_\lambda\) be the number of these blocks at \(\lambda\) (do not double for its conjugate), and \(m=\max m_\lambda>0\). Suppose every **real** eigenvalue is semisimple. Then:

* At \(D\) products or fewer, the real approximants have a positive bias floor.
* At every cap \(D+s\), \(s\ge1\), the exact optimal maximum-atom amplitude is
\[
       \Theta(\varepsilon^{-k}),\qquad k=\lceil m/s\rceil-1 .
\]
The bounded phase \(s\ge m\) has an exact real tape. Thus the real border count is \(D+1\), the exact count \(D+m\), and the actual isolated native-real RNE error under exact linear maps is \(\Theta(u^{1/\lceil m/s\rceil})\) at each admissible count (F327). The integer exponent is independent of the common Jordan lengths, in contrast to F340 over \(\mathbb C\). No statement here about fully rounded linear stages. For unequal nonreal Jordan lengths we prove the same upper and a weaker lower below, not the exact same formula.

In particular let \(J\) be a direct sum of m copies of the 0/1 permutation matrix of a 3-cycle. This is a literal restriction \((xI+yJ)v\) of matrix multiplication, with \(D=3m\), repeated nonreal conjugate eigenvalues and semisimple real eigenvalue 1. At only one spare product (\(D+1\)), exact actual isolated-RNE accuracy over the real field is \(\Theta(u^{1/m})\). Over the complex field, already at \(D\), exact linear maps and isolated RNE achieve the usual \(\Theta(u)\). The comparison is at fixed m with precision increasing, not a uniform-in-m running bound or a dense FMM exponent result.

## 1. Lower with native real products: test a chain of complex vectors

At \(R<D\) the first-slice rank obstructs approximating identity. At \(R=D\), every sufficiently close real tape can be normalized to have first slice I, and its second slice is real diagonalizable with real eigenvalues (invertible first slice forces all D terms to have nonzero x weight and independent factors). Eigenvalues of a converging sequence of matrices converge as a multiset; a target nonreal eigenvalue precludes such a sequence. This is a positive bias floor, not merely unbounded amplitude.

For \(R=D+s\) and \(s\ge1\), apply F340 §1 to any approximate real tape. Its normalized second slice \(K\) is \(O(\varepsilon)\) from \(J_\theta=J(I+\theta J)^{-1}\), and \(K-C=E\) has rank \(\le s\), where C is real diagonalizable with real eigenvalues and individual spectral projectors \(O(\Gamma)\). The \(\theta\) set is finite and real, so a chosen nonreal \(\lambda\) maps to \(\zeta=\lambda/(1+\theta\lambda)\) with imaginary part bounded away from zero, and every Jordan length is preserved. Work in the **complexification of this real calculation** for the test vectors only; no complex products have been authorized.

Around \(\zeta\), use a small fixed circle separating that cluster from all other eigenvalues of \(J_\theta\). The spectral projector of K onto this cluster is \(P_\varepsilon\), with \(P_\varepsilon=P_0+O(\varepsilon)\) by the resolvent identity on the fixed contour. Its invariant range W has dimension \(m_\lambda L_\lambda\) for sufficiently small \(\varepsilon\), by continuity of projectors (alternatively their integer trace). On W we have
\[
 \|(K-\zeta I)^{L_\lambda}|_W\|=O(\varepsilon),
\]
since \((J_\theta-\zeta I)^{L_\lambda}P_0=0\) and powers and the projector both change by \(O(\varepsilon)\). This holds even if K's cluster splits or is not diagonalizable.

Set \(k=\lceil m_\lambda/s\rceil-1\). For \(k>0\), impose
\[
 E(K-\zeta I)^j v=0,\qquad 0\le j< L_\lambda k,\quad v\in W .
\]
Each equation block costs at most s complex dimensions; \(sL_\lambda k <m_\lambda L_\lambda\), so a unit solution exists. Induction on powers gives \((C-\zeta I)^{L_\lambda k}v=(K-\zeta I)^{L_\lambda k}v\), whose norm is \(O(\varepsilon^k)\). But C has real spectrum at distance at least \(|\Im\zeta|\) from \(\zeta\), and \(\|(C-\zeta I)^{-L_\lambda k}\|\le O(\Gamma)\) by its individual projectors, with the exponent, count, and target all fixed. Thus \(1\lesssim\Gamma\varepsilon^k\). The case \(k=0\) merely uses a nonzero near-target norm and fixed product budget. For unequal lengths, the exact same proof with \(L_\lambda\) the maximum and \(n_\lambda\) the total complex dimension of that primary cluster gives \(k_\mathrm{lower}=\lceil n_\lambda/(sL_\lambda)\rceil-1\); additionally if \(m_\lambda>s\), the kernel of \(J_\theta-\zeta I\) and one constraint E give \(\Gamma=\Omega(\varepsilon^{-1})\). Neither bound establishes the uniform-length formula for arbitrary unequal partitions.

## 2. Upper without replacing scalars by complex data products

Partition the nonreal conjugate Jordan pairs into at most s groups, distributing the \(m_\lambda\) blocks for each particular \(\lambda\) as evenly as possible. Each group contains at most \(g=\lceil m/s\rceil\) blocks of each conjugate pair. The real semisimple blocks are left alone.

For each group and each conjugate pair, join its chains into one long Jordan chain by inserting a **real** scale \(\eta>0\) at each successive superdiagonal gap between original Jordan blocks, in both conjugate chains. In real canonical coordinates this is inserting \(\eta I_2\) in the appropriate boundary. No perturbation is needed if only one block of that eigenvalue was assigned to the group. The resulting target \(K_\eta\) differs from J by \(O(\eta)\). On the group, \(K_\eta=S_\eta K_*S_\eta^{-1}\), where \(K_*\) is independent of \(\eta\) (all joins are 1) and each original block at position j of g′ has its coordinates scaled by \(\eta^{g'-j}\). Scale conjugate copies identically. Thus this is a real similarity with condition \(O(\eta^{-(g-1)})\) in fixed physical coordinates. It does not depend on original chain lengths or require equal lengths for the upper.

\(K_*\) is cyclic over **the real field**: per irreducible primary polynomial (here each real quadratic for a conjugate pair), there is precisely one chain, and the factors for different pairs are relatively prime. Equivalently its minimal real polynomial equals its real characteristic polynomial (use conjugate Jordan form). Choose one real cyclic basis. By replacing its last companion column, add one **real rank-one** matrix \(B_*\) so \(C_*=K_*+B_*\) has arbitrary distinct real eigenvalues. This introduces exactly one extra ordered y product per group: compute diagonal tape for \(S_\eta C_*S_\eta^{-1}\) with the exact identity first slice, then subtract \(S_\eta B_*S_\eta^{-1}\) in the y slice. Every individual projector and the correction atom cost \(O(\eta^{-(g-1)})\) in max-product Euclidean norm by similarity, while the actual tensor bias is \(O(\eta)\) at all caps. Choosing \(\eta\) a fixed multiple of \(\varepsilon\) proves the upper. If \(g=1\) there are no joins and the resulting tape is exact. A rational 0/1 input does not imply the fixed real eigenbasis is rational, but arbitrarily good dyadic coefficient sequences retain the same exponents by F336.

## Scope, checks and prior art

The obstruction uses complex *test vectors* with a nonreal spectral parameter inaccessible to C's real spectrum. Measuring only the determinant would give at best the weaker fractional exponent \(m/s-1\) in the semisimple case; the iterated nullspace constraints yield the sharp integer rounding \(\lceil m/s\rceil-1\). Over C the detector no longer has a uniform distance to the native spectrum, and F340 is the correct comparison. Counting blocks at \(\bar\lambda\) again would give the wrong answer. Joint upper verification below checks physical real coefficients and products, not a complex rank-one tape rationalized afterward. Exact rank via pencils and rank-one companion feedback is classical [JáJá](https://epubs.siam.org/doi/10.1137/0208037), [Sumi–Miyazaki–Sakata](https://arxiv.org/abs/0808.1167). The novelty claimed here is the precise quantitative blowup across all extra-product budgets and its actual-RNE phase diagram, with no global priority assertion.

Run `python3 f341-replay/verify_real_equal_primary_tapes.py` for exact real rational replay, including unequal-length upper-only fixtures. No publication.
