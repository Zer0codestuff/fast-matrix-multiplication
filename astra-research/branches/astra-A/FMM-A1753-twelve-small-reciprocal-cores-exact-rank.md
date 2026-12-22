# A1753 — Six width-11 and six width-12 reciprocal subtotals are minimal

The smallest twelve unsettled literal subtotals in the reciprocal two-plus pilot, six in mode formats 8×7×7 and six in 8×8×8, have ordinary ranks exactly 11 and 12 respectively over the algebraic closure of Q. These are frozen-subtotal barriers, not a rank lower bound for full six-square multiplication or a closure of the complete two-plus search. Rank 153 remains the exact full construction.

## Physical pins and free parts

A1746 proposes literal rank-one contractions (the finite-field screen proposes only; exact rational rank and factors are checked). A1747 groups the contractions by held mode and requires a common legal reservation order, independence within each group. A1752 replays the literal contraction identities from the actual reciprocal tensor and verifies the stronger condition that **both** crossed evaluations vanish for every pair of chosen pins in distinct modes. Scalar signs can be absorbed into the arbitrary free factors. The exact simultaneous reservation argument is the elementary pivot construction of A1742. For the width-11 cases reserve six terms and test whether the residue can have rank at most four. For the width-12 cases reserve eight and test rank at most three. Projection to the kernels of the chosen functionals in their respective modes sends any remaining corrections to a fully specified affine family with arbitrary free vectors, not a specialization of a particular formula.

## Width 11

The rank-four assumption on the residue implies all three flattening ranks at most four. On a nonzero constant 4×4 pivot, the Schur-complement entries therefore vanish; the certificate uses some of their necessary linear consequences. A1749 finds three cases in ordinary kernel coordinates. A1751 adapts the kernel bases to the actual paired pin factors, exposing the remaining three cases. After the necessary linear substitutions, project one mode onto three explicitly recorded directions and form the degree-one Koszul flattening. A rank-one term contributes rank at most two, so ordinary rank four would imply rank at most eight. In every case the chosen 9×9 minor has a nonzero determinant constant on the entire admissible affine space, regardless of any unused rank equations. Thus the residue requires at least five terms and the subtotal at least eleven.

A1752 rebuilds the kernel coordinate maps, recomputes necessary linear Schur equations, constructs the alternating Koszul blocks independently, and expands the selected determinant via a permutation recurrence. It obtains constants -1, 4, -1, 2, -1, -5 (order in its JSON). The 18/19/16 eliminated variable counts are recorded case by case. We do not rely on the numeric residuals from A1745 or on a completeness claim about rank-one directions.

## Width 12

After adapting the kernel basis to the paired factors, each rank-three hypothesis has an invertible constant 3×3 pivot and a nonzero constant Schur entry already in an ordinary flattening. Its bordered 4×4 minor proves rank at least four for every assignment, without further equations or a Koszul projection. A1752 independently expands the minors, obtaining -2, -2, 2, -2, -2, -2.

All pins, index lists, and determinant selectors reside in A1746/A1749/A1751/A1752. This analysis remains valid as a literal subtotal result regardless of the expansions in the independently audited A1744 saturation catalogue; it does not assert that a particular small subtotal is itself a final stable envelope. Next directed open target: the six width-13 compact tensors of formats 10×8×8 (prior lower 12). Their ordinary flag shape differs, and the same adapted six/eight-pin arguments do not certify them.

Independent A1752 exact replay SHA-256 `7fec52036457bbb1936c76fde9484b3d184fdcd1a8339880966763f652f1e863`.
