# F304 — Rectangle redistribution sharpens Frobenius forward-error base to 4.941676

**Result.** The **same** two-level classical rank-seven Strassen macro of F303, with no change to physical orientations, arithmetic, or input/output norms, satisfies the sharper forward error bound
\[
 \|\widehat C-AB\|_F
 \le 1.154\,\gamma_{5L+1}\,(4.941676)^L\|A\|_F\|B\|_F
\]
under the same standard real rounding model, at \(n=2^L\), without overflow/underflow and with \((5L+1)u<1\). This replaces the previous Frobenius-output upper \(1.132\gamma_{5L+1}(5.481306)^L\); the max-entry-output bound \(3.338301\) per level is unchanged. The improvement exploits that the input to the absolute coefficient kernel is **a tensor product of two vectors**; an arbitrary-vector flattening operator norm relaxes away that fact. There is no change to the multiplication formula or \(7^L\) product count, and no claim that either worst-case bound is attained or that the new norm certificate is optimal.

## 1. Exact freedom in the Gram quadratic on separable vectors

Take a nonnegative order-three kernel tensor \(E[x,i,j]\) (for F303 it is computed from the actual displayed absolute leaf coefficients), put \(F[x,(i,j)]=E[x,i,j]\), and set \(G=F^\top F\). The squared bilinear supremum for unit Frobenius inputs is the supremum of
\[
 (a\otimes b)^\top G(a\otimes b),\qquad \|a\|_2=\|b\|_2=1 .
\]
There are redundancies among coefficients of this biquadratic form. For a rectangle \(i<i',\,j<j'\) let its two opposite pairs be
\[
 A=((i,j),(i',j')),\qquad B=((i,j'),(i',j)).
\]
In the quadratic form their contributions are \(2G_A a_i a_{i'}b_j b_{j'}\) and \(2G_B a_i a_{i'}b_j b_{j'}\). Thus any symmetric \(H\) that preserves \(H_A+H_B=G_A+G_B\) for each rectangle and is identical to \(G\) when the endpoint pair agrees in a row or column gives **exactly the same expression on all separable real vectors**. Setting \(H_B=G_A,H_A=G_B\) for all rectangles is precisely the partial transpose inside the paired input coordinates. This is a purely polynomial identity, not a heuristic perturbation to \(F\) or to the original multiplication.

The replay restricts to \(H\ge0\) entrywise (no positive-semidefiniteness requirement). Then
\[
  \sup_{\|a\|=\|b\|=1}\|F(a\otimes b)\|^2
   \le \lambda_{\max}(H)=\rho(H)
   \le \max_i\frac{(Hv)_i}{v_i}\quad(v>0)
\]
by Rayleigh and scaled row-sum bound for the nonnegative matrix. The equality between top eigenvalue and Perron radius holds for any symmetric entrywise nonnegative matrix, reducible or not. A certificate consists only of exact rectangle conservation, nonnegative rational allocations, and an integer strictly positive comparison vector. The method is a general tractable certificate for a nonnegative absolute tensor kernel, not special to the sign graph of matrix multiplication. Keeping \(H\) entrywise nonnegative is convenient for verification; we do not claim that arbitrary permitted signed reallocations cannot yield smaller upper bounds.

## 2. Macro certificate and odd tail

For the F303 49-product macro (children \(0,3,2,3,2,1,1\), in the physical trace-oriented flip encoding), there are 3728 rectangles with nonzero \(G_A+G_B\). The simple full partial transpose already gives certified **per-level** Frobenius base \(<4.957354\). Search by approximate Perron-vector-guided redistributions, then round the retained allocation for each rectangle to denominator \(2^{20}\), preserving the opposite-pair sums exactly. The resulting integer comparison checks certify
\[
 \|E_{\rm macro}\|_{\sigma}< (4.941676)^2 ,
\]
where \(\|\cdot\|_\sigma\) is the trilinear injective norm on three Euclidean unit vectors, equal here to the bilinear norm with Frobenius output. Its squared Collatz upper at the macro level is about \(596.34420265032\), not to be confused with the per-level base. All decimals used as comparison bounds in the replay are exact rationals. A rounded stored positive vector is not required: multiplying the all-ones vector by \(2^{20}H+2^{20}I\) repeatedly gives a strictly positive integer comparison vector and the bound is checked by exact rational arithmetic.

For the ordinary one-level odd tail, the simple partial transpose certifies injective norm \(<5.700734\). This gives odd-tail overhead \(5.700734/4.941676<1.154\), and no prefactor is needed for even \(L\). The resulting bound is strictly tighter than F303's full flattening certificate with Frobenius output. A search point lower for the macro injective norm is about \(23.95\), so our certificate is not used as a claim about the exact operator norm; only the rigorous upper enters this result.

## 3. Why the improved norm survives grouped tensor powers

An equality of the quadratic form on \(a\otimes b\) at one macro does **not** generally imply equality after blindly Kroneckering the arbitrary reallocated Gram against inputs that may be entangled across macro coordinate bits. Instead use the following exact fact about the original nonnegative kernels.

For nonnegative order-three tensors \(T,S\), their injective Euclidean norm is multiplicative when the tensor product groups corresponding legs. In an upper-bound proof all three test vectors may be taken nonnegative. Given test vector \(\xi\) indexed by an outer and inner leg, let \(\xi_i\) be its inner slice at outer coordinate \(i\), and likewise \(\eta_j,\zeta_k\). Then
\[
 (T\otimes S)[\xi,\eta,\zeta]
 =\sum_{ijk}T_{ijk}\,S[\xi_i,\eta_j,\zeta_k]
 \le\|S\|_\sigma
       \sum_{ijk}T_{ijk}\|\xi_i\|_2\|\eta_j\|_2\|\zeta_k\|_2
 \le\|T\|_\sigma\|S\|_\sigma\|\xi\|_2\|\eta\|_2\|\zeta\|_2 .
\]
The lower is a product of maximizing triples. This proof assumes nonnegativity in the step with the outer weights, and makes no multiplicativity claim for arbitrary signed tensors. The F303 macro's whole kernel factors exactly into grouped Kronecker products, and the forward error is componentwise bounded by that kernel before any norm is taken; plugging in the injective norm gives the stated result. Schedule, floating-point counts, and index-permutation considerations are unchanged from F303.

## Reproduction and prior scope

`f304-replay/check_rectangle_kernel.py` reconstructs the exact signed macro and its 4096 Brent certificate, verifies all rectangle constraints and the 3728 nonzero assignments in `optimized_allocations.tsv`, certifies both the partial-transpose and redistributed bounds via positive integer Collatz certificates, and checks the odd-tail arithmetic. The approximate scout is optional and its numerical optimizer is not trusted by the verifier. Raymond's standard numerical norm literature and quantum information use partial transpose and product-vector tests in other contexts; this note claims neither the operation nor nonnegative tensor norm manipulation as new general tools. The F303 prior comparisons [D'Alberto](https://doi.org/10.4236/alamt.2014.41002) and [Dumas–Pernet–Sedoglavic](https://arxiv.org/abs/2506.19405) still apply; no public priority or universal fastest/stablest assertion. No publication.
