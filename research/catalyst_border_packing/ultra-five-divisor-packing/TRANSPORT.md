# Complete transport rule between direct sums at saturated slice rank

A **packet** `(a,b)` denotes the trace tensor `MM(a,b,b)`. Consider a direct sum of source packets `(a_i,b_i)` and a direct sum of desired packets `(u_j,v_j)`; the three groups of maps can mix different summands arbitrarily. Suppose the maximum contraction ranks in the square matrix mode agree:

    sum_i a_i b_i = sum_j u_j v_j = T.

Then **the following are equivalent**, in every characteristic:

1. There is a border restriction from the source direct sum to the target direct sum.
2. There is an exact restriction.
3. There is a nonnegative integer matrix `E=(e_ij)` with

       sum_j e_ij v_j = b_i        for every source i,
       sum_i a_i e_ij = u_j        for every target j.

Individual coin tests on every row and on every column are insufficient: both sets of constraints must use the **same matrix**. No assumptions on preserving rank-one matrices, block labels, or the choice of three linear maps are required. This is a fixed-resource conversion criterion, not a scalar-product bound.

## Why these conditions are necessary even for a limit

The first and third variable spaces of both direct sums have dimension `T`. On an exact restriction, the determinant of their square slice pairing is either zero or

    const · product_i f_i^(a_i),

where `f_i=det(Y_i)` has degree `b_i`; `Y_i` is the arbitrary linear pencil produced from the target slice variables in source block `i`. This follows from the determinant of a block diagonal matrix and multiplicativity under the two square constant transformations. The property of having this factorization is projectively closed: the projective product of the degree-`b_i` form spaces maps to the degree-`T` form space by multiplication with powers `a_i`. Its image is closed; the affine cone includes the zero polynomial. Passing to the border preserves it.

The target determinant is `product_j det(X_j)^u_j`. The generic `v_j × v_j` determinants are pairwise nonassociate irreducibles, including the linear case `v_j=1`. Every `f_i` must factor into them with nonnegative exponents `e_ij`. Degrees give the first equations and unique factorization gives the second. Extending to the algebraic closure proves the obstruction over any field.

## Why these conditions suffice without a limit

For every source `i`, partition its two `b_i` axes into `e_ij` intervals of length `v_j` for each output `j`. Use matching diagonal blocks. Put the middle target matrix `X_j` in each of its blocks and zero all off-block positions. Each `i,j` interval contributes `a_i` full target rows; send a different segment of the `u_j` target rows to it. The column equations give exactly `u_j` rows, neither missing any nor duplicating them. The sum of trilinear source products now equals all the target products coefficient by coefficient.

## Examples

- Source packets `(2,5),(3,7)` produce `(8,2),(5,3)` with `E=[[1,1],[2,1]]`. Both source packets help to compute both targets.
- Source `(2,5),(3,2)` cannot produce `(2,2),(4,3)` even on the border. Both maximum slice ranks are 16; the third-space dimensions allow the target. Each width and multiplicity separately passes its coin test: `5=2+3`, `2=2`, `2=2`, `4=2+2`. But the source width 5 forces its row `(1,1)`, and 2 forces `(1,0)`; these give output multiplicities `(5,2)` rather than `(2,4)`.
- If the remaining variable-space dimensions also coincide, `sum_i b_i²=sum_j v_j²`, there can be **no nontrivial border conversion** within this class. Indeed `sum_i (sum_j e_ij v_j)² ≥ sum_j v_j²`, since each target occurs at least once. Equality requires exactly one nonzero entry per row and per column, always 1. The source and target packets must agree up to permutation.

A common nonsquare aspect ratio in the two slice axes is handled by tensoring every summand with the same rectangular matrix multiplication to square those axes, as in [the main note](README.md). The common scale in the width equations cancels. Positive constructions also work directly with the rectangular blocks.

## Near saturation

If `D=sum_i a_i b_i − sum_j u_j v_j>0`, source `i` with `p_i=a_i−D>0` still contributes a mandatory divisor `f_i^(p_i)` to **every** maximal target slice minor. Every nonzero source minor omits `D` rows total and so omits at most `D` from the `a_i` repeated blocks. Consequently each active row requires `sum_j e_ij v_j=b_i`, jointly subject to `sum_i p_i e_ij ≤u_j`. Proper projective incidence for the common product of the `f_i^(p_i)` gives the same border necessity as the one-source proof. This partial case is not asserted sufficient.

Replay with `python3 -B transport.py | cmp - transport.json`. The dynamic search by rows and an independent two-column enumerator agree on the filtered small scan. All reported positive small cases also have their full sparse trilinear expansions checked.
