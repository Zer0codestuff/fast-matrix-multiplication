# Actual RNE: fixed product layer lower survives a comparison-driven decoder

B local structural delta to the audited affine/nominal-zero entropy theorem ec0878ef… and median small-ball variant 36ed5688…. This extends the *scope* of that negative theorem to a finite adaptive decoder menu. It does not allow adaptive modification of the paired-product layer, variable-precision calls, or decoder operations beyond the stated menus.

## Model and conclusion

Fix the same dyadic affine pregates, isolated p-bit data-product layer and bounded uniform p-bit stored inputs. The decoder may select, even by an oracle depending on every input, a member of a finite menu of M distinct fixed dyadic affine RNE decoder circuits. Each branch reads only the common rounded product words and constants. All branches that can achieve small output error must be nominally correct almost everywhere in the sense below. Allow a different selection on every evaluation or precision, with the finite menu coefficients fixed as p grows. Branch selection can in particular be a fixed program with B adaptive binary comparisons, M≤2^B. If a family has actual limiting RMS coefficient O(u), or a median coefficient O(u), then
```
                       r + log₂ M = Ω(E log w)
```
in the fixed-circuit precision-first regime. In particular with O(E) branch decisions, constant count per unit-width output still cannot give bounded O(u) relative RMS against growing w. Even an oracle that could peek at hidden phase residues for selecting the branch would not escape this bound. This is not a lower for branches mutating pregates/products or reading raw data in their arithmetic.

## Proof

Use the audited affine model, max-volume basis in the common product layer, and nonzero/zero phase splitting. In almost every macroscopic chart and conditional coarse symbol context, the common hidden vector V is uniform in the unit cube of dimension d≥E. The dependent product bins have at most 2^(d+2(r−d)) possibilities, with all zero-tap and affine-only refinements absorbed by macro/residue info as in ec0878ef…. Refine charts for the finite collection of decoder branches **upfront**, with shared basis and product spacings; use the union of their decoder grid periods or a common dyadic multiple. This is allowed because no branch count enters input dimension or the fixed-circuit precision limit. Every such branch nominally correct for the operator has the same effective decoder on independent basis homogeneous bilinear polynomials: linear independence ensures its E×d coefficient matrix is the unique one representing the exact target. Thus, for the common basis, each such branch's leading scaled error is D V plus a branch-specific macro-conditioned lookup of the dependent bins. The retained physical-output projections, singular floor and witness determinant from the entropy proof can be chosen from this **common** D, not branchwise.

If a fixed branch does not nominally compute the target polynomial identically, its nominal physical error vanishes only on a proper polynomial zero set of the continuous macroscopic input. For that branch actual error tends to this nonzero error off that null set, so its scaled error cannot enter a fixed bounded small-error ball except on a set of probability tending to zero. Use a union bound over the finitely many nominally wrong branches at each fixed size. This also handles branches correct only on algebraic hypersurfaces or triggered only by exact finite-precision ties; any branch correct on an open full-dimensional piece is already nominally correct globally by the polynomial identity principle.

For the projected common error Y=F V, bound its density as in 36ed5688… by the inverse of an m-column determinant; adding the inaccessible input shift and decoder output affects only centers. The union of small-error balls over **all** branches and dependent-bin labels has at most M·2^(d+2(r−d)) centers. Consequently the same median/lower-L² calculation holds with the extra log₂ M term; quantitatively it adds a factor M^(−1/m) to the lower amplitude with m≥3E/8. One can state the universal loss as
```
 relative RMS/u (and median scale/u) ≥
        c γ^(−5/2) sqrt(w) · 2^[−(16/3)γ − 8 log₂ M/(3E)],
        γ=r/E≥1 .
```
(The proof's absolute constants may shrink when using a uniform bounded-uniform poor-gate threshold.) To pass to the precision-first limit, compute the simultaneous error vectors of all **nominally correct** fixed branches from the same digital torus and take their pointwise minimum norm; the minimum over a finite set is continuous in the norms. Any arbitrary selector has error no smaller than this minimum, except on the vanishing nominally-wrong success events. Open-set portmanteau handles strict large-error events. Finally taking logs proves the stated r+log M lower. This is the usual finite-menu/union logic applied to exact observed product coarse symbols, not an independence assumption about actual comparison branches.

Potential use: approaches that replace a linear decoder by many adaptive choice thresholds in a constant-work correction do not eliminate the lower in this fixed-product model. Numerically useful changes seen so far (data FMA, precision-dependent coarsening) affect the arithmetic of the product layer itself; those are outside this lemma.
