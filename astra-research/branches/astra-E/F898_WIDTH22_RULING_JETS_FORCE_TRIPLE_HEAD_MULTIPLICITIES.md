# F898. Ruling-contained short jets force every residue-head multiplicity to be a multiple of three

Private new constraint on a collapsed, rather than uniform, \(P=2m\) chart. Consider a saturated length \(3t\) arc for full \(\langle2,2,t\rangle\) with error order m and \(P=2m\). Suppose the full primitive short order-m jets are contained in a rank-two free short subspace \(L_R\). By F897 its residue annihilator must be a rank-one ruling. Assume more precisely that \(L_R\) is itself an integral physical ruling (or that the jets are contained modulo \(\epsilon^m\) in an integral physical ruling lifting that residue one). After swapping sides or a common regular physical change, the primitive short second columns are then all \(O(\epsilon^m)\). Then:
* all \(3t\) labels have pole \(2m\);
* every DISTINCT projective residue head occurs with multiplicity exactly \(3b_G\) for an integer \(b_G\ge1\), with \(\sum_G b_G=t\);
* after the exact width-lattice normalization, the two complementary second-column slices split into blocks \(W_G\to Z_G\) with dimensions \(b_G\to 2b_G\), attached to those short-head groups.

This is not a classification of arbitrary collisions; the full order-m ruling containment is essential. In particular do not replace it by the weaker condition that all first residues lie on a ruling. Nor do we prove that the grouped reduced slices come from independent full matrix multiplication arcs at each group.

## 1. Width gauge and a sharp dimension equality

Write the short space as \(U\otimes V^*\), with column 1 holding all short jets mod \(\epsilon^m\). The two complementary slices come from column 2, have effective pole at most m, and are jointly concise in physical dimensions 2 on the output side and 1 on the input side. By F897 all terms must be maximal and the width-lattice equality of F896 applies: normalize the long factors through a width gauge and take out their common \(\epsilon^m\) factor. Write \(\bar B,\bar C\) for their *residue* evaluation and synthesis maps \(B^*\to k^{3t}\to C\). After gauging, the two reduced column-2 slices differ from their native coordinate slices only by a width cross between disjoint extreme slots. In particular the combined square map of the two column-2 slices, both restricted to their physical column-2 input width vectors, is invertible: in the native coordinate order it is identity plus an operator supported on this common square-zero cross. Thus \(\bar C\) has rank \(2t\), and \(\bar B\) rank at least t even restricted to that one physical input width channel.

For both column-1 slices multiply the integral gauged tensor by \(\epsilon^m\) and reduce. The coefficient is zero, because the gauging has lost at most order m on the original error and leaves all native width identities unchanged. On the tape these two equations are
\[
       \bar C D_\ell\bar B=0,\qquad
       D_\ell=\operatorname{diag}(\eta_i\,\ell(p_i)),
\]
for physical first-column covectors \(\ell\in U^*\); \(\eta_i\) are the nonzero normalized scalar units and \(p_i\in U\) the nonzero primitive first-column residue heads. Choose \(\ell_0\) nonzero on every \(p_i\), so \(D_{\ell_0}\) is a unit. Orthogonality now bounds \(\operatorname{rank}\bar B\le 3t-\operatorname{rank}\bar C=t\). Therefore the two ranks are exactly t and \(2t\), and the column-2 input width channel maps isomorphically to the t-dimensional subspace \(L_{\rm terms}=\operatorname{im}\bar B\) of labels.

## 2. Split labels by a diagonal projective coordinate

Choose a second covector \(\ell_1\) independent of \(\ell_0\). The ratios \(\ell_1(p_i)/\ell_0(p_i)\) have one distinct scalar value per distinct projective head. The two cancellations imply \(L_{\rm terms}\) is invariant under their diagonal: it is exactly \(D_{\ell_0}^{-1}\ker\bar C\), by the rank equality, so \(D_{\ell_0}^{-1}D_{\ell_1}L_{\rm terms}\subseteq L_{\rm terms}\). Therefore it splits into its coordinate-group intersections \(L_G=L_{\rm terms}\cap k^G\). Put \(b_G=\dim L_G\), and \(Z_G=\bar C(k^G)\). Since the diagonal \(D_{\ell_0}\) preserves all label groups, \(\ker\bar C\) splits in them as well, and each intersection has dimension \(b_G\). Thus the \(Z_G\) form a direct sum of the FULL output C with \(\dim Z_G=n_G-b_G\), where \(n_G=|G|\). Pull the \(L_G\) back to width subspaces \(W_G\) in the column-2 input channel through its isomorphism with \(L_{\rm terms}\).

## 3. Count two complementary slices per group

Each reduced column-2 slice factors through \(\bar B\), a termwise diagonal coefficient, and \(\bar C\). Thus on \(W_G\) its output lies in \(Z_G\). The square combined map of the two such slices from two copies of the input width to C was invertible already, so its restriction to \(W_G\oplus W_G\) is injective. Hence \(\dim Z_G\ge 2 b_G\) for each group. Summing, both sides total \(2t\), so equality holds in EVERY group: \(n_G=3 b_G\). Nonempty G implies \(b_G\ge1\). This yields the stated direct sum block decomposition of both complement slices.

For an arbitrary lifted rank-two DVR subspace whose residue is a ruling, F897 still forces all poles maximal, but its complement need not be exactly one physical column at higher orders. The argument above is stated only when a genuine integral ruling approximates the jets, which makes the width-cross combined map and the two pure leading first-column coefficients literal. No separate mode compression or exact subarc has been inferred.
