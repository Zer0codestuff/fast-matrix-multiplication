# Terminal fusion alone cannot stabilize the signed RS matching tape

Local numerical obstruction for the one-private exact signed tape used by C892 §1 and by the audited affine subfield construction. It explains why our successful FMA algorithm includes coarse-grid preconditions and a cross correction rather than simply fusing the old private subtraction. This is a gate-layout lower, not a general FMA instruction-count bound.

## 1. Statement

Use iid continuous Uniform[−1,1] inputs, stored at p bits with unlimited exponents. Precision p→∞ for each fixed tape. For each physical output edge e=(i,j), use a unique private nominal product −L_e(X) R_e(Y), with
```
 L_e = A_{i,w} + signed sum of distinct coordinates on lanes <w,
 R_e = −B_{j,w} + signed sum of distinct coordinates on lanes <w.
```
All coefficients are ±1 and the last lane occurs only as displayed. Each L_e uses at least ell≥24 terms. Assume its input pregate is one ordinary RNE of this exact linear sum on original stored data (a stable long summation whose result is correctly rounded would meet this assumption); likewise either take R_e exact or one ordinary RNE of its exact sum. Fuse private product and precomputed shared correction at p (or give this final combination exact arithmetic). The shared correction uses any d-dimensional **fixed linear output span**, evaluated exactly or with O(u) stage errors that remain in that span. In particular this covers exact decoder linear maps applied to d nonprivate product values, evaluated with any fixed arithmetic that is consistent to first order. It does NOT allow an independently rounded shared decoder whose error can leave the stated span. Then the actual relative RMS coefficient has lower
```
 liminf_p RMS_relative/u ≥ (1/√384) sqrt[(1−d/E)_+ · ell/w] − 1 .
```
Drop the final −1 for exact final combination. For the signed RS tape of block size k=m² with w≥2, ell=1+(w−1)(m−1), so with d=o(E), this grows like k^(1/4). It remains on the literal mask, since distinct desired edges never repeat.

## 2. A unique last-lane term forces independent conditional encoder variation

On a compact macro chart excluding nonconstant binade boundaries and nominal zero linear forms, every stored input coordinate of binade e has scaled lattice spacing a=2^(e+1)≤1 (for |x|≤1), and its finite residues are uniform by equal rounding-cell Riemann sums. Use even periods for ties. For private L_e, let S_e=2·2^floor(log₂|L_e|), frozen on these macros; define the scaled pregate rounding error ε_e.

Fix a physical column j and all macros and all precise needed stored residues except the final-lane input A_{i,w} residues for rows i incident to j. Since the graph is simple, the rows are distinct within this column. The unfixed residue of row i enters just ε_(i,j) in this column's block (the last lane is absent in all other terms). Thus the ε values within this block are conditionally independent. If |L_e|≥2, then a≤1≤S_e/2, and varying that residue makes the rounding error an equally spaced discretization over one S_e period, shifted by fixed other residues. Away from a shifted midpoint ties, its variance is S_e² (1−N^−2)/12 for N=S_e/a≥2. At ties, the even-period law splits endpoints and gives at least that variance. Hence always ≥S_e²/16 there, independent of the shift.

Under the macroscopic input law, a signed sum of ell_e independent uniform terms has variance ell_e/3 and fourth moment ≤3(ell_e/3)². Paley–Zygmund on its square gives Pr(|L_e|≥√(ell_e/6))≥1/12. For ell_e≥24 this amplitude is at least 2 and S_e²≥ell_e/6. Thus E of the conditional variance above is ≥ell_e/1152. In each fixed physical column block the unconditional second-moment matrix of ε dominates this times identity by total conditional variance. We do not assert independence across column blocks or assume independent rounding noise by hand.

## 3. Use final-lane right input as an orthogonal witness

The first-order left pregate perturbation vector has entries ε_e R_e(Y). In L² over the independent bounded inputs, its part Z_e=−ε_e B_{j,w} is orthogonal to its part using any lower right lane. Retain just Z. Across different physical columns j≠j', the variables B_{j,w},B_{j',w} have independent mean-zero macros, so the covariance of Z is block diagonal, even though left ε may be correlated. Within each j block right variance is 1/3 and independent of left; therefore E[ZZ^T]≽(ell/3456) I_E. If both preforms are rounded, the first-order right perturbation L_e(X)ε^R_e is orthogonal to the left one conditional on both macroscopic inputs: left and right stored residues independent, and each one-round homogeneous linear form has zero conditional residual mean when *all* its input residues are allowed (grid subgroup through zero, paired ties-to-even). No artificial device noise is invoked.

Project orthogonally to the complement of the fixed shared correction output span, so its roundoff cannot cancel these dedicated perturbations. Projected pre-FMA RMS/u has lower sqrt(ell(E−d)/3456). Product of two pregate errors is O_size(u²) and harmless. A terminal actual FMA's own rounding error can change this by at most u||T||_{L²}+o_size(u), since the combined unrounded quantity tends to the target on fixed bounded input; all omitted/tiny events are covered by compact chart exhaustion. Exact stored target Frobenius energy tends to Ew/9. Divide and apply Minkowski to obtain the displayed result.

This is why the positive fixed-coefficient two-call FMA compiler doesn't merely fuse its last subtraction: it recovers p-exact coarse private factors, and evaluates the cross term separately at controlled amplitude. Pregate implementations with deliberately biased internal rounding, output corrections outside the stated linear span, or altered tape layouts fall outside this focused obstruction.
