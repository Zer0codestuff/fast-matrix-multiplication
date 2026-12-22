# F360 — Big CW powers: optimal pole 2h in a wide range, universal linear lower, exact leading order

Let \(T_B\) be the big CW algebra multiplication tensor of F358, \(D=q+2\), with nonsingular symmetric \(B\), and let \(T_B^{\otimes h}\) be the **full structure tensor** of the h-fold tensor product algebra. All statements are native real/complex at fixed h and q, at the exact minimum border count \(D^h\), with max-atom norms and Frobenius bias \(\varepsilon\). Assume \(q\ge3\), or definite native-real B with \(q=2\) (the quadratic-pole cases of F358). Then
\[
  \Omega(\varepsilon^{-(3h+1)/2})
       \ \le\ \Gamma_{\min}(\varepsilon)
       \ \le\ O(\varepsilon^{-2h}).
\]
The sharp exponent is **\(2h\)** when \(q\ge2^h+1\) over C or for generic nonsingular real signatures, and already when \(q\ge 2^{h-1}+1\) for real definite B. All ranges here use the fixed-h order of limits. This is separate from knowing one seed's exponent: it bounds arbitrary near-minimal decompositions of the whole power, not only tensor products of a selected degenerating tape. For small fixed q and growing h no exact exponent is asserted beyond the bounds above. By F327 the sharp actual isolated RNE phase in the matched cases is \(\Theta(u^{1/(2h+1)})\), with exact linear maps and native-field unit balls. Not \(\omega\), not a full floating-point pipeline lower.

Additionally, **the minimum polynomial-factor leading order is exactly \(2h\)** for all q≥2 (including q2 split), independent of the wide-range condition above. This absolute approximation order is not normalized error degree nor by itself a lower for Bini interpolation sample count.

## 1. Joint profiles of arbitrary nearby power tapes

Normalize the identity slice of a length-\(D^h\) near tape. The generator matrices of each tensor factor commute in the common native diagonal basis and their individual joint projectors have norm \(O(\Gamma)\). As in F349/F358 the orbit of the unit under products of those generator matrices spans the whole space: the standard algebra monomial basis comprises a per-factor choice of \(1,x_i,z\) with z represented by one product of generators. The nearby basis remains valid, hence the whole joint profiles \(\mathbf p_i=(p_i^1,\ldots,p_i^h)\), \(p_i^l\in\mathbb K^q\), are distinct. Marginal profiles in a particular factor need not be distinct. The corresponding \(\sigma_i^l\) is the relevant degree-two product of its generator coordinates.

The algebraic relation inside factor l gives
\[
      p_i^l(p_i^l)^\top = B\,\sigma_i^l + E_l(\mathbf p_i),
\]
where \(E_l\) is a fixed-degree matrix polynomial with coefficients \(O(\varepsilon)\), obtained by expressing the approximate multiplication error in the whole near cyclic basis. Every profile is uniformly bounded because the generator matrices remain bounded operators. Thus \(E_l\) has norm \(O(\varepsilon)\) and Lipschitz seminorm \(O(\varepsilon)\) on that compact set. This point is essential: the error can depend on **all** generator coordinates, and cannot be treated as an error affine only in the l-th factor's eigenvalues. All calculations transpose physical coordinate products as bilinear coefficients; Euclidean norms and the analytic bound use the usual Hermitian norms over C.

Rank one on the left and nonsingularity of B give \(|\sigma_i^l|=O(\varepsilon)\) and \(\|p_i^l\|=O(\sqrt\varepsilon)\). For two different profiles i,j, use the same rank-two/definite-inertia step as in F358 to bound the difference of the two \(\sigma^l\)'s by \(O(\varepsilon\|\mathbf p_i-\mathbf p_j\|)\). Applying the symmetric-outer-product inequality gives
\[
 \|p_i^l-p_j^l\|\ \|p_i^l+p_j^l\|
         \ \le\ C\varepsilon\|\mathbf p_i-\mathbf p_j\| .
\]
This holds also for equal marginal profiles (then LHS zero), and at all pairs of joint nodes. As in F358 the q=2 complex split case is not authorized by the rank-two/inertia step used here.

## 2. Sign tree yields O(ε) transversal coordinates

Partition the finite profiles recursively. At a node of the partition tree some factor labels were already processed along the path; on its remaining subset their variations are \(O(\varepsilon)\). Among unprocessed labels choose l with maximum radius \(R_l=\max_i\|p_i^l\|\) in that subset, and choose a profile vector \(a_l\) attaining it. If \(R_l=O(\varepsilon)\), all remaining labels are already small in that subset and stop. Otherwise \(\|\mathbf p_i-\mathbf p_j\|\le O_h(R_l+\varepsilon)=O_h(R_l)\) in this subset, since previously processed variations are small and all remaining radii at most \(R_l\). Comparing any marginal with \(a_l\), at least one of the distances to \(+a_l,-a_l\) is \(O(\varepsilon)\): their product has size \(O(\varepsilon R_l)\) and their maximum is at least \(R_l\). Partition into those two sign clusters (choose arbitrarily if both apply). In each cluster the new processed variations are \(O(\varepsilon)\). Induction over at most h levels is uniform over tapes and allows different factor orders on different branches.

For a fixed label l, the tree nodes where it is processed form an antichain of depth at most \(h-1\), hence at most \(K=2^{h-1}\) anchors. Every \(p_i^l\) is within \(O(\varepsilon)\) of the span of these anchors or zero. In q variables the annihilating covectors have dimension \(\ge q-K\). If \(q\ge2K+1\), this dimension is strictly larger than the maximum totally isotropic dimension for a nonsingular symmetric form over C (at most \(\lfloor q/2\rfloor\) by polarization). Therefore one can choose a **unit** covector \(v_l\) in it with \(|v_l^\top Bv_l|\ge c>0\), uniformly by compactness of the fixed-dimensional Grassmannian. Use a fixed-dimension subspace of the annihilator if it is larger than needed. Over real definite B any nonzero such subspace suffices. This proves \(|v_l^\top p_i^l|=O(\varepsilon)\) for every factor and node in the specified ranges.

The target algebra element \(\prod_l (v_l^\top x^l)^2\) equals \(\prod_l (v_l^\top Bv_l)\cdot\prod_l z_l\ne0\) with uniformly bounded below norm. Its evaluated matrix in the approximation tends to the target in norm uniformly over the unit choices of \(v_l\). Yet its eigenvalues on all near nodes are \(O(\varepsilon^{2h})\), so its operator norm is \(O(\varepsilon^{2h}\Gamma)\). This proves the matching lower at fixed h,q.

## 3. A linear-in-h lower without large q

Put \(R=\max_l R_l\) on the whole joint node set, \(R=O(\sqrt\varepsilon)\). Take just one maximal-norm anchor in each marginal. All its marginal profiles are within \(O(\min(R_l,\varepsilon R/R_l))\) of its line (if a marginal is zero, use any line). The maximum of that minimum is \(O(\sqrt{\varepsilon R})=O(\varepsilon^{3/4})\). For at least one dominant group \(R_l=R>0\), the bound is \(O(\varepsilon)\). Kill the one anchor with a unit covector retaining \(|v_l^\top Bv_l|\ge c\) as above (possible with q≥3, or q≥2 definite). Applying the same nonzero product of squares yields eigenvalues \(O(\varepsilon^{\,2+3(h-1)/2})\) and thus the qualitative linear lower \((3h+1)/2\). This estimate does not presume all other radii are comparable or all nodes have the same sign per factor. If a direction is zero identically it merely strengthens the contradiction with a near nonzero target product.

For the upper, tensorize the F358 \(q+2\)-product rational/real construction at common scale \(t=O_h(\varepsilon)\); max tensor atom norms multiply and bias is \(O_h(t)\) by multilinearity. The identity slice gives the border-count floor. There is no claim of an independently perturbable product-oracle lower with variable h or q.

## 4. Absolute leading order and the Loewy-length test

More generally, for a local finite-dimensional algebra generated by nilpotents \(x_1,\dots,x_q\), if a degree-\(\ell\) monomial in the generators is nonzero, a polynomial-factor degeneration of its full multiplication tensor at count D must have leading power \(b\ge\ell\). Indeed divide the whole tape by \(t^b\) via one factor, normalize its nonzero identity slice, and view the joint profiles as rational functions in t. They tend to zero by eigenvalue continuity of the nilpotent generators. Hence every nonzero one is \(O(t)\) by integer valuation. The nonzero degree-\(\ell\) product forces \(1\lesssim t^\ell\Gamma\), while this rescaled tape has \(\Gamma=O(t^{-b})\). No assumption about positivity or model of floating error enters.

For \(A_B^{\otimes h}\) choose a nonzero quadratic socle generator in each factor and multiply their monomials, giving \(\ell=2h\). Tensoring the \(b=2\) ordinary affine-circuit polynomial-factor construction (including q=2 split if using its standard coordinate-scaled grid) gives leading order \(2h\), so the lower is attained. This is a fixed characteristic-zero statement about such a family, not a generic degree-order lower across unrelated tensors; normalized error degree governs both the polynomial approximation and interpolation and is a different parameter.

Primary context: [Bläser–Lysikov](https://arxiv.org/abs/1606.04253), [Landsberg–Michałek](https://arxiv.org/abs/1504.03732) for the CW algebra and border decompositions; [Ganesh–Koiran–Oliveira](https://arxiv.org/abs/2608.10179) for absolute degeneration order/error-degree terminology. The sign-tree proof is an all-tape quantitative statement, not an attribution of a new CW algorithm or proof of the ordinary rank. Replay `python3 f360-replay/verify_cw_sign_split_and_power_tapes.py` checks the partition combinatorics in artificial bounded pair-difference fixtures and exact tensor-power coefficient/identity scales using the rational q≥2 base scheme. No publication.
