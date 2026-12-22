# A1742 — Six more exact rank-14 barriers in the reciprocal two-plus frontier

A1734 found six new literal 14-product, 10×10×10 subtotals of the exact 153-product reciprocal seed, each with a previous lower bound 13. All six have **ordinary rank exactly 14 over the algebraic closure of Q**, hence in characteristic zero. The result uses eight actual compatible rank-one contractions and a *constant* rank-six flattening minor that is independent of every substitution freedom. It is not a classification of all two-plus envelopes and is not a global lower bound for matrix multiplication.

## Clean-pins lemma and the actual eight contractions

For a fixed tensor and mode, suppose independent contractions φ_1,…,φ_r give literal rank-one paired dyads D_1,…,D_r. There is a simultaneous reservation in any formula with the same width: pick r original free factors whose φ-coordinate matrix is invertible, choose linear combinations h_j normalized by φ_i(h_j)=δ_ij, and rewrite
```
T = sum_j D_j h_j + sum_(nonchosen slots i) P_i [u_i − sum_j φ_j(u_i) h_j].
```
The second sum has at most the original width minus r. No compatibility with a chosen decomposition is assumed. The same replacement can then be applied in another mode if its contractions annihilate the prescribed factors of the reserved terms.

A1737–A1738 found two four-dimensional flag spaces in different held orientations, then used their common normalized eigendirections to locate **eight literal rank-one slices**, four in each of two physical modes. Those flags are a discovery device, not a hypothesis of the proof. A1741 directly reconstructs all physical tensors, verifies all eight rank-one slice identities with the actual paired factors, checks independence of both four-functional sets, and proves both crossed evaluations are zero. Thus both groups can be reserved simultaneously. Suppose rank≤13; after removing the eight terms the residual has rank≤5.

Project in each of the two pin modes onto the common four-functional kernel (dimension six), preserving every factor from the other pin group in that mode. This projection can be made without assumptions on the free factors h_j. Their possible residual contributions are arbitrary six-vectors. So in the two kernel bases obtained from the pin factors the projected residual has the form
```
U0 + sum_(j=0..3) a_j ⊗ e_j^B ⊗ w_j
   + sum_(j=0..3) a_(j+4) ⊗ w_(j+4) ⊗ e_j^C ,
```
with both signs absorbed into free w, 48 scalar variables in total. The original A dimension is 10, and the eight fixed a vectors span 7. A rank≤13 formula would force the A versus B×C flattening of this exact affine family to have rank≤5.

## Constant minor certificates

A1739 computes the exact affine family from the physical subpacket and records all variable entries. A1740 locates an invertible fully specified 5×5 minor and a **constant** nonzero Schur-complement entry in each case. This is stronger than an ideal infeasibility claim: all six explicit bordering minors are constant and nonzero for arbitrary values of the 48 variables. The second exact implementation A1741 independently reparses the original physical formula, rebuilds the coordinate projections and affine factors, and expands the selected 6×6 determinant by Leibniz. In every case only one nonzero permutation product survives. The constants in the documented order of the six cases are (-4,9,3,8,60,36).

The residual therefore has rank at least six for every choice; restoring the eight charges gives rank≥14. The old 14 products show equality. There is no genericity, characteristic-dependent screen, or promise of eventual rational reconstruction in this conclusion.

The six physical index lists, pin functional/factor data, exact determinant row/column selectors, and one nonzero permutation per determinant are in the A1738–A1741 JSON artifacts and their local scripts. The larger rationally saturated two-plus covers in A1732 remain separate; this certifies these six explicit subtotals only.

Independent A1741 replay output SHA-256 `ec1f4cda62309bbd335d5da33bdb6a7b417c3b663f481080c75c45a8041b7321`.
