# D857 — Output-aligned ancillary lanes, and a classwise DPS obstruction

D856 used the same tape in each ancillary coordinate. A finite bank of different exact tapes can instead run on different coordinates, without requiring exponentially many auxiliary products, **if after term permutation and reciprocal rescaling they have the identical ordered output factor list** \(W_i\). All dimensions and the nominal term count \(r<abc\) are the same; terms are nonzero. Let \(\mathbf h^{(j)}=(\|U_i^{(j)}\|_F\|V_i^{(j)}\|_F\|W_i\|_F)_i\) denote a tape's vector of nonnegative term amplitudes. Define
\[
  \Phi_{\rm mix}:=\min_{p\in\Delta}\bigl\|\sum_jp_j\mathbf h^{(j)}\bigr\|_2^2.
\]
There is an exact-linear D856-type implementation with \(s=\Theta(\sqrt{k})\) and \(sr^k\) products, \(O(s\log(2s)r^k)\) linear operations, with terminal normwise RMS \(O_{\mathrm{bank}}(w\|A\|_F\|B\|_F(\Phi_{\rm mix}/(acb^2))^{k/2}/\sqrt{s+2})\); this rate is sharp up to bank constants in worst input for the specified iid implementation with true independent adjacent binary SR in normal range. No arbitrary input-adaptive or minimax claim. This upper may be strictly below every tape in the given bank, but says nothing about an outside stronger comparator.

## Contraction proof

Split the ancillary slots into blocks of tape labels. On each coordinate run the corresponding exact \(U^{(j)},V^{(j)}\) linear encoding. All use the common \(W\) output reconstruction, so the vector-pairing exact identity still holds: each original lane's inner product is transformed by the orthogonal central wrapper on the whole contracted physical axis, and the lane-dependent formulas compute the output pairing on the new coordinates individually. Normalize each lane's two factors by reciprocal scalars so that \(\|U_i^{(j)}\|^2=\|V_i^{(j)}\|^2=h_i^{(j)}/\|W_i\|\); no change of \(W\) or tensor. This uses exact real linear maps, possibly irrational; no rounded-linear version is claimed here.

The squared-input tests are block diagonal across lanes. Their trace product gives \(\Phi(p)=\|\sum p_j\mathbf h^{(j)}\|^2\) after dividing each trace by s; the symmetric quadratic coupling now contains \(\Psi_{\rm pair}(p)=\sum_{ij}p_j\|U_i^{(j)}V_i^{(j)}\|^2\|W_i\|^2\). The partial trace tests are block-diagonal dyads, one \(u^{(j)}v^{(j)\top}\) per lane for each external row/column pair. Their ordinary trace is the sum of corresponding entries of \(U_i^{(j)}V_i^{(j)}\) over lanes. Hence the two coupled recurrences are exactly D856's with
\[
 A_*(p)=\Phi(p)/(acb^2),\quad
 B_*(p)=\Psi_{\rm trace}(p)/(acb^2),\quad
 \Psi_{\rm trace}(p)=\sum_i\|W_i\|^2\|\sum_jp_jU_i^{(j)}V_i^{(j)}\|^2 ,
\]
and \(z=s(\Psi_{\rm pair}(p)-\Phi(p)/b)/(acH_+)\). The traceless-sector coefficient is \(O_{\mathrm{bank}}(1/s)\), because the whole test is block diagonal, its squared Frobenius norm is only \(O_{\mathrm{bank}}(s)\), and \(H_\pm=\Theta(s^2)\). The gap \(A_*-B_*>0\) is uniform in \(p\): triangle bound each \(\|\sum p_jUV\|\) by \(\sum p_j\|UV\|\le\sum p_jh_i^{(j)}/\|W_i\|\). For any label with \(p_j>0\), D856 strict \(\Psi<\Phi\) shows strictness in at least one slot. Positivity on the compact simplex gives the uniform gap, so both signed Lyapunov proofs and the leaf arguments carry over with uniform constants.

For an exact optimal mixture \(p_*\), round proportions to rational counts with denominator s within \(O(1/s)\), using only its positive support. The inner product of \(\sum p_j\mathbf h^{(j)}-\sum p_{*j}\mathbf h^{(j)}\) with the minimizing vector is exactly zero: at the minimum the directional derivatives between every two positively weighted labels are zero. Thus \(\Phi(p_s)-\Phi_{\rm mix}=O(1/s^2)\) (not \(O(1/s)\)), enough for a bounded factor over k levels with \(s\asymp\sqrt{k}\). This removes any rationality restriction on the optimal weights; implementation uses the exact whole number of lanes for each label.

## Negative controls and one matched finite example

For the common-W rectangular \(2\times3\times2\) example, the simple Strassen+outer-product scheme has two pairs of exactly equal output factors with squared term amplitudes \(4,1\). Swapping the two pairs in one lane yields two tapes with \(\Phi=36\); equal lane mixing changes each pair's contribution from \(5\) to \(2(3/2)^2=9/2\), giving \(35\). **The stronger scalar comparator ties:** both pairs have orthogonal U- and V-factors from disjoint inner coordinates, so the rational replacement
\[
 (u,v),(x,y)\mapsto (u+x,(v+y)/2),(u-x,(v-y)/2)
\]
preserves all coefficients and has the same \(\Phi=35\), with \(\Psi=21\). Thus the sample bank shows strict convexification but does **not** show an advantage over the best scalar tape. The favorable stable rectangular bound \(A_*=35/36<1\) also holds for that simpler scalar rebase.

For the published DPS48 tape, a stronger obstruction rules out all physical real GL gauges as beneficial bank members, even when a separate entangling gauge is allowed on each tensor-power member. Its W-rank-one class has 32 slots of identical squared amplitude \(8\); rank-two has 16 of amplitude-square \(16\). Within each class **separately**, all three weighted incoming and outgoing normalized squared projectors agree: they are respectively \(8I_4\) and \(4I_4\) without the constant class amplitude. Under arbitrary simultaneous physical GL gauge, drop orthogonal factors using polar decomposition; the remaining matrices are \(e^{X_j}\) with \(X_j\) symmetric. Along \(e^{tX_j}\), \(\log\|e^{tX_j} M e^{-tX_{j+1}}\|_F\) is convex as the half-log of a nonnegative weighted sum of exponentials in the two eigenbases. Thus the product amplitude is log-convex and the **sum** within a class is convex. Classwise projector balance gives zero derivative at the origin, proving each class sum separately minimal there. Tensor products of the class projectors show the same for each tensor type; taking unions gives each W-rank \(2^e\) class in a depth-L tensor power, even under arbitrary physical GL transformations mixing the physical tensor digits. Amplitudes are constant within each such class at the original tape. Physical gauges and admissible per-term rescalings preserve W-rank, so output alignment preserves the classes regardless of permutations. Applying the classwise sum bound to each lane, then Jensen in each class, forces \(\Phi(p)\ge512^L\). Thus no improvement via the standard physical-equivalence family. This does not exclude other scalar tapes with genuinely new fixed-W coefficients (D858 examines one local family) or matrices mixing the ancillary channels at a deeper coefficient level.

## Quantitative D856 gap (independent appendix)

Let \(m=\min(a,b,c)\), \(D_0=abc\), \(r<D_0\). Then
\[
 \Phi-\Psi\ \ge\
 \max\left(\frac{D_0-r}{r},\,
           \frac{(D_0-r)^2}{r(m-1)}\right).
\]
Use the identity flattening of D856: each term in that size-\(D_0\) matrix has the singular values of V scaled by \(\|U\|\|W\|\), because its entries factor as U in the free left-only coordinates, W in right-only coordinates, and \(V_{lj}\) across the grouped row and column. Regroup symmetrically to use U instead if its maximal matrix rank is smaller. Truncate each term to its largest singular atom, forming an approximant of rank at most r. The squared Frobenius tail of one term is at most \(\|W\|^2(\|U\|^2\|V\|^2-\|UV\|^2)\), since \(\|UV\|^2\le\|U\|^2\sigma_{\max}(V)^2\) and similarly if truncating U. Each tail has rank at most \(m-1\). For any rank-at-most-r approximant the distance from the \(D_0\) identity is at least \(\sqrt{D_0-r}\) in Frobenius and \(D_0-r\) in nuclear norm, by testing an orthonormal basis of its kernel (for nuclear, test the orthogonal kernel projector, operator norm one). Triangle and Cauchy over r tails, and \(\|R\|_*\le\sqrt{m-1}\|R\|_F\), prove the two inequalities. This is a quantitative gap for the **variance coupling**, not an improved matrix multiplication rank bound.

Reproducibility: verify_D857_aligned_output_lane_certificate.py and its JSON check the classwise exact projector balances and the toy rectangle/tied scalar control. The closest-point bank theorem and quantitative inequality are analytic; the finite replay does not replace them.

