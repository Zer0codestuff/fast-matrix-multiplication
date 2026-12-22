# D862–D863 — Sharp 24-slot distance within the DPS48 fixed-output arc

Let \(a=1+t\ne0\) parametrize the D858 exact rational 48-slot family, over \(\mathbb C\) or \(\mathbb R\). Compare two distinct regular parameters **with their common ordered projective W directions**, allowing any physical GL gauges preserving each W ray individually, and independent reciprocal term rescalings. At most 24 correspondingly labeled product tensors can be identical. Conversely an explicit rational representative of the whole family keeps the same 24 labeled slots as the original tape at every regular parameter, so any two parameters attain **exactly 24 changed products** in this comparison. Projective W directions are distinct across the slots, so matching two product tensors with the same ordered W representatives forces matching their labels. This statement does not compare an arbitrary global permutation of W rays implemented by a discrete external automorphism, nor rule out smaller indirect steps through other components or rank-47 decompositions.

## Global lower: eight independent K3,3 conflicts

In the printed D858 chart, exact polynomial replay gives, for every ordered pair of labels i,j,
\[
 U_i(t)V_j(t)=a^{e_{ij}}U_i(0)V_j(0)
\]
whenever the base product is nonzero, with \(e_{ij}\in\{-1,0,+1\}\). A zero base product stays zero. There are 1,504 nonzero pairs, of which 212 each have exponents −1 and +1, and 1,080 have zero exponent. All 2,304 products are checked by all five coefficients after clearing the denominator \((1+t)^2\); the replay compares 184,320 scalar coefficients.

For a common middle gauge and per-slot rescalings, the tensor product of the two cross products \(U_iV_j\) and \(U_jV_i\) is invariant: the middle matrices cancel directly, and the factors \(\mu_i/\mu_j,\mu_j/\mu_i\) cancel in their tensor product. If i and j are both frozen between a and a', this invariant must be the same at both parameters. If both products are nonzero and \(e_{ij}+e_{ji}\) is +1 or −1, this forces \(a'=a\), with no root-of-unity exception. Exactly 72 unordered pairs have nonzero exponent sum, split into eight disjoint complete bipartite \(K_{3,3}\) components. The explicit two sides of each component are in the replay. A shared-slot set is independent in every component and therefore contains at most three of its six vertices, proving the upper of 24 frozen.

The pointwise projective output stabilizer does not enlarge this class of physical gauges. Each W-rank-one ray \(x_i y_i^\top\) preserved by \(G_C W_i G_A^{-1}\) forces \(G_C x_i\) proportional to \(x_i\) and \(y_i^\top G_A\) proportional to \(y_i^\top\). The linear equations \(XW_i\parallel W_i\) on X, and \(W_iY\parallel W_i\) on Y, each have modular rank 15 over the 16 matrix variables, certified on all 32 rank-one W slots. Scalars are always exact solutions, so this is a global statement that both factors are scalar. Those scalars are absorbed by the admitted term rescalings and common middle gauge. This does not claim that a **setwise** projective automorphism of the W-ray palette must be scalar.

## Exact upper: one balanced choice of sides

Use
\[
  G(t)=
  \begin{pmatrix}
  1&d&d&0\\0&1-d&-d&0\\
  0&-d&1-d&0\\0&d&d&1
  \end{pmatrix},\qquad d=\frac{t}{2(1+t)}.
\]
It has determinant \(1/(1+t)\). For the selected 24 labels, an explicit scalar \(\mu_i(t)\) equal to either 1 or \(1/(1+t)\) satisfies
\(U_i(t)G(t)=\mu_i(t)U_i(0)\) and \(G(t)V_i(0)=\mu_i(t)V_i(t)\). Apply the reciprocal scales \(\mu_i^{-1},\mu_i\) to those two factors respectively; on the other slots any reciprocal choice is allowed. All 768 polynomial/rational zero equalities are checked exactly in the replay. Both the common gauge and selected scalars are invertible for every regular t. The graph certificate verifies that the selected labels are one complete side of each of the eight components, and the global lower proves that each distinct parameter pair then changes all remaining 24 products.

The supporting linear algebra also independently checked the tangent-space analogue: after removing per-slot scalar coordinates and one scalar middle direction, exact affine intersection of 48 frozen-slot constraint blocks yields 3,421 distinct consistent subspaces; the maximum simultaneously frozen is 24. This was the initial way to find the explicit subset. The global K3,3 proof is simpler and no longer relies on local tangent feasibility.

Because D858 exhausts the nearby fixed-W component modulo gauge, this also proves a sharp local threshold at the base for modifications that actually change the quotient component parameter, keeping W fixed. The 24-moving-term subsum is therefore exactly constant along the rational replacement, but its own tensor rank is not established by this note. Four-slot patch uniqueness of the full DPS tape was checked separately in D860–861; intermediate packet sizes are not classified here.

Reproducibility:
- verify-D862-DPS48-arc-minimal-moving-slots.json (55f67f48...) / verify_D862_DPS48_arc_minimal_moving_slots.py.
- verify-D862-DPS48-exact-24-slot-arc.json (80caccda...) / verify_D862_DPS48_exact_24_slot_arc.py.
- verify-D863-DPS48-arc-weighted-overlap.json (05c7c50b...) / verify_D863_DPS48_arc_weighted_overlap.py.

