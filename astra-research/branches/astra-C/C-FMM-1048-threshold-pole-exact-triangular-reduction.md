# C1048. Exact threshold pole P=m reduces to ordinary rank of a two-step triangular perturbation

Assume a hypothetical saturated \(\langle2,2,t\rangle\) arc for even t, as in E F825–826 and C1047, and **maximal individual scalar pole \(P=m\)**, the error order. Then after a width-lattice choice there is an honest constant tensor of ordinary rank at most \(3t\) of the form
\[
 X\longmapsto X\otimes I_t + \Delta_X,\qquad
 \Delta_X:\ K^2\otimes W_0\to K^2\otimes W_m
\]
with width subspaces \(W_0,W_m\) disjoint and \(\Delta_X\) zero on the other width inputs. Here \(X\) is the same physical \(2\times2\) slice variable, and \(\Delta\) is linear in X. Conversely any such nonzero-error triangular tensor of ordinary rank \(3t\) yields a saturated Laurent approximation with \(P=m=1\) by scaling that one width block. Thus the threshold case is an exact algebraic reduction to a triangular perturbation class, not an unrestricted border-rank exclusion. Arcs \(P>m\) are not reduced.

## 1. Exact duality of two width lattices

Write \(\eta_i=\varepsilon^{-p_i}\omega_i\), \(\omega_i\) a unit. F826 supplies all \(i\ne j\) width overlaps of valuation ≥m. It furthermore implies \(\nu S_{ii}\ge p_i\) for **every** term at \(P=m\), not only the most polar: apply a full slice to each of the four physical elementary transforms of \(b_i\) and expand by the decomposition; offdiagonal summands are integral since \(P=m\), and the native/error left side is integral. Pick a short X with \(a_i(X)\) a unit and use primitiveness of \(b_i\); hence each self overlap has valuation ≥p_i.

Let \(L_C\subset R^{t*}\) be the width lattice of all physical rows of all C factors, and \(\overline L_B\subset R^t\) the width lattice of all physical rows of all \(\varepsilon^{m-p_i}b_i\). Both have full rank, e.g. by C1047, or the invertible block stressed below. The previous overlap conditions give
\[
  \overline L_B \subseteq \varepsilon^m L_C^\vee.
\]
This inclusion is equality. Fix any individual physical output/input channel pair, with short matrix unit X so its corresponding actual width block equals \(I_t+O(\varepsilon^m)\). Multiplying it by \(\varepsilon^m\) gives a sum of dyads with left factors in \(\overline L_B\), right factors in \(L_C\), and integral \(\omega_i a_i(X)\). If V and W are lattice bases, the resulting matrix is \(V D W^\top\) with D integral, but its determinant has valuation exactly tm. Thus \(d(\overline L_B)+d(L_C)\le tm\). The displayed dual-lattice inclusion gives the opposite inequality, proving equality of lattices. The dual symmetric identity \(\overline L_C=\varepsilon^m L_B^\vee\) is proved the same way. All lattices here live in actual width modules, not quotients of the term index vector space.

## 2. Integral products after one exceptional gauge

Write \(\overline L_B=U\,\mathrm{diag}(\varepsilon^{b_1},\dots,\varepsilon^{b_t}) R^t\) in Smith coordinates. Since both originally defined lattices lie in the standard width lattice, equality gives \(0\le b_j\le m\). Let \(G=\mathrm{diag}(\varepsilon^{-b_j})U^{-1}\), acting on the two long legs by inverse transpose. Then \(G\overline L_B=R^t\), \(G^{-T}L_C=\varepsilon^m R^{t*}\). Thus the gauged individual term can be written
\[
 \omega_i a_i\otimes
  [\,\varepsilon^{m-p_i}G b_i\,]\otimes
  [\,\varepsilon^{-m}G^{-T}c_i\,],
\]
where both bracketed factors and the total scalar are now integral. Zero factors on reduction are allowed. The width gauge is an exact stabilizer of the native tensor. For an original error coefficient in physical width positions i,j, first absorb U and \(U^{-1}\) into regular units; its new valuation is at least \(m-b_i+b_j\ge0\). On reduction it survives only at \(b_i=m,b_j=0\). Taking the limit term by term gives exactly the announced (ordinary-rank) triangular tensor. The native tensor itself is not asserted to have rank \(3t\): the boundary equality of valuation loss m is precisely why the off-diagonal error may survive.

Conversely, for such an exact triangular tensor with rank ≤\(3t\), give its target width block \(W_m\) weight1 and source \(W_0\) weight0, using any intermediate complementary weights in [0,1] (0 or 1 sufficient). This fixes native slices and sends the single triangular block to \(\varepsilon\Delta\). All original constant terms have total scalar pole at most 1 after assigning primitive factors, so the quantitative obstruction F826 gives equality \(P=m=1\) if \(\Delta\ne0\). The generic rank-3t Koszul lower precludes using fewer terms. No result here rules out exact rank \(3t\) for an arbitrary such perturbation; later work can use its special diagonal \(X\otimes I_t\), a square-zero common error ideal, and the absence of more than one cross-width direction.
