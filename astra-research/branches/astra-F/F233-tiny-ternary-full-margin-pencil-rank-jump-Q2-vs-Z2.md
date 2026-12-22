# F233 — Ternary 3×3×2 pencil: rank 3 mod 4 and over Q₂, rank 4 mod 8 and over Z₂

All 18 coefficients are 0, ±1. The binary tensor has full marginal dimensions (3,3,2). Its ranks are:
    F₂ and Z/4: 3
    Z/2^j (j≥3) and Z₂: 4
    Q: 4
    Q₂, R, C: 3.
Thus unlike F230, the local **fraction field** already has the small rank, while the integral valuation-ring formulas do not. This is a fixed ordinary tensor, not a rank assertion for matrix multiplication. Explicit three-term mod-4, four-term mod-8, and four-term rational certificates are in the local replay. A bounded-coefficient example this small also makes the second-order obstruction visible independently of the anchor compiler.

The two 3×3 slices are
    A=[[-1,-1,-1],[0,-1,1],[0,0,-1]],
    B=[[-1,-1,1],[0,1,-1],[1,-1,-1]].
Since det A=−1, set M=A⁻¹B=[[3,0,−4],[−1,0,2],[−1,1,1]]. A three-product decomposition is equivalent to similarity-diagonalizing M over the coefficient ring: the first slice factors as L diag(α_i) Rᵀ= A, so all three factors are invertible, each α_i is a unit, and A⁻¹ B is similar to diag(β_i/α_i). Conversely if M=P diag(d) P⁻¹ columns of AP and corresponding rows of P⁻¹ with third factors (1,d_i) give three products. Fewer than three cannot represent invertible A. This works over the residue rings and Z₂ and does not rely on a field-only rank test.

## Modulus 4 versus modulus 8

With P=[[1,0,4],[5,6,5],[4,7,5]] (det 39 odd), direct substitution modulo 8 gives
    P⁻¹ M P = N = [[3,4,0],[4,3,0],[0,0,6]].
Modulo 4 this is diagonal with entries (3,3,2). Modulo 8 the polynomial projector (N−3I)² is diag(0,0,1). Any diagonalizing similarity would have to split the same rank-two and rank-one projector summands, because the only idempotents of the residue local ring are 0 and 1. On the first summand it would diagonalize 3I+4J with J=[[0,1],[1,0]], hence after subtracting the scalar and reducing the divided equation modulo two, diagonalize J over F₂. But J has repeated eigenvalue 1 and is not scalar (nonsplit Jordan), impossible. A fourth product suffices modulo eight: subtract the rank-one correction 4(1,1,0)ᵀ(1,1,0) from N's second slice, leaving diag(7,7,6), and add back the single correction.

## Integral upper rank four to every precision

Over Z₂ the two clusters, with residues 1 and 0, can be separated by successive unit shears (each off-block step has unit spectral difference mod2). Thus in their exact lifted block basis the first 2×2 block is 3I+4J₀, J₀≡J mod2, and the final one-dimensional block is already scalar. Subtract 4uvᵀ in the first block with u=(1,1+2a), v=(1+2b,1+2c), a,b,c∈{0,1}. Then J₀−uvᵀ≡I mod2. The reductions of (J₀−uvᵀ−I)/2 vary by
    [[b,c],[a+b,a+c]]
as a,b,c vary, i.e. by the entire even-entry-sum hyperplane of binary 2×2 matrices. Both cosets of this hyperplane contain a split simple-spectrum matrix: diag(1,0) has odd sum; [[1,1],[0,0]] has even sum. Choose that target. The adjusted block diagonalizes over Z₂ (and every residue ring) by the same iterative unit shears, since these two residues are distinct. Restore the rank-one correction, giving rank four. Independent replay explicitly constructs the 4-product decompositions modulo 2^j for j=3,…,16. The lower bound at all j≥3 and over Z₂ reduces modulo eight.

## Over fields

The characteristic polynomial is (t+1)(t²−5t+2), with quadratic discriminant 17. It splits with three distinct real/complex roots, and with three distinct roots over Q₂: the quadratic has the two simple roots 0 and 1 modulo two, which lift by Hensel; neither Q₂ root equals −1 since the quadratic evaluates to 8 at −1. It is not split over Q, so no rational three-product formula. For a rational four-product witness, choose a cyclic vector and make M companion in the basis (v,Mv,M²v); the replay finds such a vector. Replace only the last companion column with the companion column for t(t−1)(t−2) (rank-one correction). The adjusted matrix diagonalizes over Q, so restoring that correction adds just one product. This rank-four claim uses an explicit tensor certificate, not a general max-rank classification.

Replay: `f230-higher-modulus-obstruction/seek_ternary_small_pencil.py` (deterministic candidate), `verify_ternary_small_pencil.py` (three explicit tapes), and `verify_ternary_pencil_integral_upper.py` (higher precisions). No priority claim or publication.
