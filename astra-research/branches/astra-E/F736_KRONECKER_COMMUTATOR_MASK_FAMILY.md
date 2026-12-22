# F736. An unbounded family of four-variable masked multiplications separating ordinary Koszul from rectangular commutators

Private constructive verification, no publication. This generalizes the mechanism of F730/F735 beyond the original 3×3-powered mask. It is a border-rank **lower** for structured multiplication, not for unmasked square multiplication, and it does not assert the true exact rank or true width slope.

## The family and its lower bound

Fix n≥3, write ell=n−1, and number physical row and column coordinates 0,…,n−1. Let

    J = diag(0,1,…,n−1),
    rho(i) = (i+2) mod n, for i=0,…,ell−1,
    U = sum_i E_(rho(i),i),
    V = sum_i E_(rho(i),i+1).

The tensor S_(n,t) multiplies the structured n×n matrix aI+bJ+cU+dV by an arbitrary n×t matrix. Over characteristic zero, and every characteristic not dividing 2(n−1)(n−2),

    border rank(S_(n,t)) ≥ nt + ceil( ell(ell+1)t/(2ell+1) ).

For a uniform positive-characteristic family with n a multiple of 3, one may replace J with diag(j mod 3); this alternative is valid in every characteristic other than 2. In each case four variables suffice. In characteristic zero they are linearly independent: the two diagonal tensors are independent and the two off-diagonal matrices have distinct disjoint supports.

The reference is the identity. Fix normalized generator J; its two commutators [J,U],[J,V] equal the consecutive-shift pencil L_ell up to simultaneous invertible diagonal scalings and output permutation, with one extra zero row. Indeed row rho(i) has first block nonzero at column i with coefficient alpha_i=rho(i)−i, and second at column i+1 with coefficient beta_i=rho(i)−(i+1). For the nonwrap positions alpha_i=2,beta_i=1; last coefficients are −(n−2),−(n−1). In the mod-3 alternative with n divisible by 3, the input indices i,i+1 and row rho(i) always have all three colors distinct. Thus all required coefficients are nonzero in the stated cases. Choose a first input scale nonzero, then choose its row scale so alpha_i becomes 1, and the next input scale so beta_i becomes 1. This triangular recursion realizes the canonical pair

    P = [I_ell | 0],   Q = [0 | I_ell].

For ell column blocks and ell+1 row blocks take X=[I_ell;0], Y=[0;I_ell]. The rectangular commutator array X⊗P + Y⊗Q is square of size ell(ell+1) and has integral determinant ±1. Explicitly it sends basis vector (j,i) to (j,i) if i≤ell−1, plus (j+1,i−1) if i≥1. Each total index k=j+i gives a separate block. For k≤ell−1, the source and target j both range 0,…,k; the first term is the diagonal and the second triangular. For k≥ell, source j starts at k−ell while target starts at k−ell+1 and they have the same size; the second term is the diagonal under this one-index shift, and the first triangular. Every diagonal entry is 1. Tensor with I_t and use F735's common Strassen compression with N=nt and m+n_aux=2ell+1. This proves the claimed all-good-characteristic rank bound.

## Pure Koszul comparator, any axis and any projection

For any contraction Q of the four-variable leg that is invertible, all normalized slices preserve the common (n−1)-dimensional physical core omitting row/column 1, and induce scalar action on its one-dimensional quotient. Therefore every normalized commutator has rank at most ell t. For an exterior projection to d=3 in degree p=1, eliminating two reference blocks in the Koszul matrix shows its rank is at most 2nt+ell t. This holds for a dense set of triples and hence all triples by polynomial closedness of the rank cut. Dividing by 2 yields ordinary Koszul bound at most ceil(nt+ell t/2) for this d,p. All other d≤4 and degrees are capped by max(nt,4nt/3) using only source/target dimensions, which is ≤nt+ell t/2 for n≥3. On either long axis, dimensions cap the ratio at nt+4. Thus for t≥ceil(8/ell) this is a comparison over **all** orientations and preliminary projections, not just against a selected Koszul stencil. The unrounded width slopes differ by

    ell(ell+1)/(2ell+1) − ell/2 = ell/[2(2ell+1)].

For example, n=6 and width t=11 gives geometric border rank≥96 in characteristic zero (66 + 30), while every ordinary pure Koszul after projection and permutation gives at most 94 (ceil(66+27.5)). At n large the per-width separation tends to 1/4. The comparison allows a constant number of ordinary substitutions on the short four-variable leg (at most four extra paid directions) and hence still separates slopes. This note does not claim a matching bound for arbitrary adaptive substitutions on both long axes of these larger networks; F733 handles that separately for the original n=3 triangular diagram.

## Scope of the method

The F735 simultaneous compression obstruction and general Huang–Landsberg auxiliary family are the prior algebraic setting. A length-ell Kronecker block with an invariant quotient now supplies a width slope and an explicit maximal rectangular block realization without numerical searching. For the irreducible 3×3 mask in F730, ell=2 gives the same 21/5 coefficient; S_(3,t) above is not asserted equivalent to that earlier tensor. The higher-n family is structured/banded (four common scalar coefficients), so its lower bound does not imply the same for an unrelated arbitrary matrix factor. A naive independent-cell upper is (3n−2)t from the support; no matched upper record or improvement is claimed.
