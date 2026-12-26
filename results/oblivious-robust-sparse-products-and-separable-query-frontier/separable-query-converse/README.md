# The aspect-ratio obstruction for oblivious separable sparse recovery

This is a converse to the [oblivious robustification](../robust-contraction/README.md).
It also gives an exact query-only optimum, without the one-sparse map restriction, at the volume cap used by that theorem.

Fix output order \(d\), \(k\ge2\), and axis lengths \(n_i\ge k\). An oracle takes arbitrary real linear maps \(L_i\) on the separate axes of an unknown tensor \(X\) and returns \(X\times_1L_1\cdots\times_dL_d\). The volume of a query is the product of its output lengths. All queries must be selected independently of the input and of all oracle answers, using arbitrary private or shared coins independent of \(X\). The measurable randomized decoder sees the answers and seed and must recover every \(k\)-sparse real tensor exactly with probability at least \(2/3\), over the seed and its coins. In particular any finite relative-tail error guarantee of the previous theorem entails this exact-sparse requirement.

Suppose each query has volume at most \(k\), and the list has at most \(q\) queries and total volume at most \(V\), for every seed. Then
\[
 q \ge c_d (1+\log k)^{d-1},\qquad
 V \ge c_d k \left(\frac{1+\log k}{1+\log(2+q)}\right)^{d-1}.
\]
Moreover \(V\ge c_{d,C} k(1+\log k)^{d-1}\) whenever
\(q\le C(1+\log k)^{d-1}\), for fixed \(C\).
These apply even to arbitrary dense real maps, unrestricted local computation and nonlinear decoding. A deterministic exact scheme with dense maps attains
\[
 q=O_d((1+\log k)^{d-1}),\qquad V=O_d(k(1+\log k)^{d-1}).
\]
Its decoder may take exponential time and its coefficient heights are not bounded here. The exact upper is a translation of classical universal hyperbolic-cross multivariate interpolation, not claimed as a new interpolation theorem. The converse explains why the nonadaptive robustification has multiple aspect ratios even when measurement access itself is free.

## 1. Restrict to rectangular supports

Set \(K=2^T\) with \(T=\lfloor\log_2 k\rfloor\), so \(k/2<K\le k\). For each tuple of nonnegative integers \(\mathbf t=(t_1,\ldots,t_d)\) summing to \(T\), use the support consisting of the first \(2^{t_i}\) indices of axis \(i\). There are
\[
 P=\binom{T+d-1}{d-1}=\Theta_d((1+\log k)^{d-1})
\]
such profiles. These are valid supports by the length hypothesis. Put independent continuous standard normals on the \(K\) entries of a chosen fixed support, zero elsewhere. For each fixed seed, the combined linear map restricted to that support must have rank \(K\) for any positive-probability exact recovery. Indeed, if its rank is smaller, the conditional Gaussian in the kernel directions is nondegenerate, independent of the observations in the orthogonal complement. No measurable decoder, deterministic or randomized with independent coins, hits that conditional unknown continuous vector with nonzero probability. This holds even if the decoder is granted the support.

A query with output lengths \(\boldsymbol\ell=(\ell_1,\ldots,\ell_d)\), volume \(v=\prod_i\ell_i\), has restricted rank at most \(\prod_i\min(\ell_i,2^{t_i})\) by the rank formula for Kronecker products. As exact recovery succeeds with probability at least \(2/3\) for every fixed tensor, averaging over these Gaussians and seeds shows that the expectation over seeds of the sum of restricted query ranks is at least \(2K/3\) for each profile. This is a fixed-input distribution argument for a finite set of support shapes; no seed-dependent choice of input is made. Summing over profiles, define the contribution of a single query
\[
 F(\boldsymbol\ell)=\sum_{\mathbf t:\sum t_i=T}
 \prod_i \min(\ell_i,2^{t_i})/K .
\]
Then \((2/3)P\le \mathbb E\sum_{\rm queries}F(\boldsymbol\ell)\).

## 2. Bound the total profile contribution of each query

All positive output dimensions are integers; ignore zero-volume queries. Let \(a_i=\log_2\ell_i,\ b_i=\lfloor a_i\rfloor\), and \(\rho=v/K\). The normalized rank term is
\[
 \rho\,2^{-\sum_i(a_i-t_i)_+}
 \le \rho\,2^{-\sum_i(b_i-t_i)_+}.
\]
Write \(u_i=t_i-b_i\), \(\Delta=T-\sum b_i\), and \(s=\sum(-u_i)_+\). If \(\rho\le1\), then \(\Delta\) is nonnegative, at most \(\log_2(1/\rho)+d\). Ignoring the lower bounds \(u_i\ge-b_i\) only increases the profile sum. For given negative mass \(s\) and signed sum \(\Delta\), the nonnegative mass is \(s+\Delta\). The number of integer tuples with these masses is at most
\[
 C_d(1+s)^{d-1}(1+s+\Delta)^{d-1}.
\]
This follows by choosing the negative coordinate set, distributing mass \(s\) there, and distributing the positive mass over the other coordinates, with zero allowed in the latter set. Empty sets are handled as having one zero-mass choice. Since \(1+s+\Delta\le(1+s)(1+\Delta)\), a summation with weight \(2^{-s}\) yields
\[
 F(\boldsymbol\ell)\le C_d\rho(1+\log_2(1/\rho))^{d-1}
 \quad (0<\rho\le1).
 \tag{1}
\]
If \(1<\rho\le2\) (the original cap \(v\le k<2K\)), then \(-1\le\Delta\le d\). The signed-mass sum is again bounded by \(C_d\) since any legal \(s+\Delta\ge0\), and \(\rho\le2\). Thus with \(r=v/k\in(0,1]\), both cases give
\[
 F(\boldsymbol\ell)\le C_d r(1+\log_2(1/r))^{d-1}.
 \tag{2}
\]
All constants here depend only on fixed order \(d\).

The right side of (2) is bounded by an absolute \(d\)-dependent constant; summing over at most \(q\) queries proves the first lower bound. It is also bounded by \(C'_d\sqrt r\) on \(0<r\le1\). Split queries at \(r_0=(q+1)^{-2}\). All smaller ones contribute in aggregate at most \(C'_d\). On the larger ones, the factor \((1+\log_2(1/r))^{d-1}\) is at most \(C_d(1+\log(2+q))^{d-1}\). If \(P\) is larger than \(3C'_d\), inserting the total volume bound \(V\) (per seed) gives the displayed \(V\) inequality. For bounded \(P\), the single-support rank argument already requires \(V\ge (2/3)K\), which suffices with constants. If \(q\le CP\) for fixed \(C\), choose instead a fixed \(r_0>0\) so small that the right side of (2) on \(0<r\le r_0\) is at most \(1/(3C)\). These queries contribute at most \(P/3\); the larger ones contribute at most \(C_{d,C} V/k\), proving the stronger volume bound at optimal-order query count. The proof applies also to randomized query lengths. The rank argument would not establish this sum-over-profiles obstruction for an adaptive query family.

If the axis lengths are not all at least \(k\), the same proof with only profiles \(2^{t_i}\le n_i\) gives the corresponding bound in terms of the number of these feasible profiles.

## 2a. A second lower bound for signed one-sparse maps

The actual sketch construction has one-sparse maps with entries in \(\{-1,0,1\}\) in every axis. These maps also obey a finite-information bound, even though the claimed algorithm operates over the reals. Let \(N=\prod_i n_i\) and \(1\le k\le N\), with no separate length condition. For each fixed seed, use a uniformly random \(k\)-subset of the \(N\) positions and independent fair signs on that subset. The input entropy is \(\log_2\binom Nk+k\), bounded below by \(c k\log_2(2N/k)\). Exact recovery with error at most \(1/3\), over the input and independent seed, implies by Fano's inequality that the answers carry \(\Omega(k\log(2N/k))\) bits of conditional mutual information given the seed. The constant-small cases follow also by considering one unknown sign. Both the actual support and signs are chosen independently of the seed.

Fix the seed. Every output coordinate in every query is an integer sum of at most \(k\) signed entries. Let its preimage under the separable one-sparse maps have size \(u\). Its mean is zero, and its variance is exactly \(ku/N\): conditional on the support, the original entry signs are independent, and each eligible coefficient has absolute value one. Maps with zero columns are allowed. Each original index belongs to at most one preimage per query. Therefore the sum of variances of all output coordinates over all queries is at most \(kq\), where \(q\) bounds the number of queries.

For an integer-valued random variable \(Z\), its entropy in bits is at most
\[
 H(Z)\le \tfrac12\log_2\bigl(2\pi e(\operatorname{Var}Z+1/12)\bigr)
       \le C\log_2(2+\operatorname{Var}Z).
\]
The first inequality follows by adding an independent continuous uniform variable on \([-1/2,1/2]\), which yields differential entropy exactly \(H(Z)\) in bits and adds variance \(1/12\), then using the Gaussian maximum-entropy inequality. Applying entropy subadditivity over the at most \(V\) scalar outputs, padding unused outputs with zero, and concavity of the logarithm gives, for every seed, an upper bound \(CV\log_2(2+kq/V)\). Hence
\[
 V\log(2+kq/V)\ge c k\log(2N/k).
 \tag{3}
\]
Because each query has volume at most \(k\), \(V\le kq\); the function \(v\log(2+kq/v)\) is increasing for \(v>0\). Thus \(q\ge c\log(2N/k)\). This floor combines with the aspect-profile lower when those hypotheses hold. It shows, for example, why exact one-sparse recovery for arbitrarily long axes cannot share the unrestricted dense-map constant-query bound at \(k=1\). It is only a bound for signed one-sparse maps, not a finite-word assumption on all real oracle access.

## 3. Exact dense maps at the lower-bound order

For each axis \(i\) choose distinct real nodes \(z_{i,j}\), one per coordinate. The multi-index moment of degree vector \(\mathbf m\ge0\) is
\[
 \mu_{\mathbf m}=\sum_{\mathbf j} X_{\mathbf j}\prod_i z_{i,j_i}^{m_i}.
\]
Use the hyperbolic cross \(\prod_i(m_i+1)\le2k\). Its moments determine every \(k\)-sparse tensor uniquely. Here is a short interpolation proof. For any distinct \(s\le2k\) tensor coordinates consider the evaluation of all multivariate monomials on their \(s\) distinct node tuples. Their evaluations span \(\mathbb R^s\): for each node tuple multiply coordinate-linear separators against each other tuple and normalize. Greedily take monomials in graded lexicographic monomial order, retaining an evaluation if it is linearly independent of those already retained. The retained set is a downward-closed set of size \(s\). If a monomial was dependent when considered, its multiple is also dependent when considered, since multiplication of evaluations by the same coordinate monomial preserves the dependence and strictly smaller monomials stay strictly smaller in this monomial order. Thus every divisor of a retained monomial was retained, giving the downward-closed property. A retained index \(\mathbf m\) has all \(\prod_i(m_i+1)\) divisors in this set, so that product is at most \(s\le2k\). Therefore the evaluation of the stated hyperbolic cross has full column rank on any \(s\le2k\) positions. Two different \(k\)-sparse tensors cannot have the same moments. Exhaustive support enumeration and linear solving is an exact (not time-efficient) decoder.

Collect these moments in dyadic boxes of exponents \(0\le m_i<2^{u_i}\). Use all nonnegative profiles \(\sum u_i=U\) for \(U=\lceil\log_2(2k)\rceil+d\). For every requested moment, taking \(u_i=\lceil\log_2(m_i+1)\rceil\) initially gives sum at most \(U\); increasing some exponents reaches \(U\). Thus the boxes cover the cross. There are \(O_d((1+\log k)^{d-1})\) boxes and their entire volumes are \(2^U=O_d(k)\); each is one query with dense Vandermonde factors on the axes. Partition each box into \(O_d(1)\) smaller Cartesian boxes of volume at most \(k\), exactly as Section 3 of the sibling proof. The queries remain separable, giving the asserted exact dense upper at the optimal order of both query count and total volume. No claim is made that dense Vandermonde maps preserve input sparsity or yield the robust numerical theorem. That is why the signed one-sparse maps in the sibling construction matter.

The hyperbolic-cross universal interpolation is classical; see [Sauer, Prony's method in several variables: Symbolic solutions by universal interpolation, J. Symbolic Computation 2017](https://www.sciencedirect.com/science/article/pii/S0747717117300342) and the Oberwolfach 2016 report on recovery of sparse exponential sums. The prior 2024 ICLR result [Optimal Sketching for Residual Error Estimation for Matrix and Vector Norms](https://openreview.net/pdf?id=RsJwmWvE6Q) concerns one bilinear \(SAT\) sketch and tail-norm estimation, not multiple volume-capped queries recovering all coefficients. The same-model ESA 2026 robustification motivates aspect ratios, but its data-dependent column grouping does not supply this nonadaptive converse. Targeted searches through Dec 26 2026 on multiple Kronecker/sketch aspect profiles and separable sparse reconstruction found no equal-scope general-query converse. This companion and the one-sparse robust upper form one scoped result; no scalar MM rank or general raw-query lower is inferred.

The exact controls enumerate bounded shape profiles and their restricted rank sum, including literal rational Vandermonde evaluation on all small sparse supports, and check the dyadic box coverage. They support, rather than replace, the proof.
