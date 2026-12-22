# Two shared cross products: sharp real border nine, with a universal integral first-order tape

Serafin's December 12, 2026 preprint [*Exact tensor rank of two cross products with a common vector*](https://lemmata.iol.berlin/batched-cross-product-rank/), §7, asks whether real rank-nine tensors can tend to the shared two-cross-product tensor, whose real exact rank is ten. They can. In fact there is one first-order nine-product tape over the integers, and it gives optimal native approximation width for every field of characteristic different from two and every number of columns. This is a fixed structured matrix-space action, not an ordinary square multiplication rank claim.

## 1. Literal nine-term identity

Let x^0,x^1 be the two input columns and z^0,z^1 the two output covectors. For each of the three cyclic orders (i,j,k) of (0,1,2), put

    P_i(t) = u_j (x_i^1 + t x_k^0) (z_i^0 - t z_k^1)
           - u_k (x_i^1 + t x_j^0) (z_i^0 - t z_j^1)
           + (u_k - u_j) x_i^1 z_i^0.

These are three simple trilinear products per i with all coefficient polynomials in Z[t]. Their constant parts cancel. The coefficient of t is

    u_j x_k^0 z_i^0 - u_k x_j^0 z_i^0
    -u_j x_i^1 z_k^1 + u_k x_i^1 z_j^1.

Summing cyclically gives the signs of both determinants. The exact full polynomial identity is therefore

    sum_i P_i(t) = t T_2 + t^2 E,
    T_2 = det(u,x^0,z^0) + det(u,x^1,z^1),
    E = sum_cyclic(-u_j x_k^0 z_k^1 + u_k x_j^0 z_j^1).

Thus T_2+tE has rank at most nine over R for every real t≠0 and tends to T_2. More generally, over each field K the displayed polynomial gates are defined over K itself. For every commutative base ring the tape is a formal coefficient identity; no numerical interpolation, division, roots of unity or extension are used in writing it.

## 2. Optimality and all widths

For m columns write T_m=sum_w det(u,x^w,z^w). For any characteristic different from two the first-leg Koszul flattening is the direct sum of m copies of L(Y)=tr(Y)I_3-Y^T, up to fixed ordering/sign conventions. L is invertible: tr(L(Y))=2 tr(Y), and L^{-1}(Z)=(tr(Z)/2)I_3-Z^T. Each simple tensor has Koszul rank at most two, as the 3-by-3 wedge factor has rank at most two and both other vectors form one dyad. The closed determinantal rank bound gives border rank at least ceil(9m/2), including over R in its Euclidean topology and over every field after extension to its algebraic closure.

Pairing wires and multiplying a five-term exact single-wire tape by t for an odd leftover gives a native first-order tape with ceil(9m/2) slots. Hence all these lower bounds are attained. The previously checked literal integral five-term tape for one leftover is included in verify.py and all its positions are tested. Thus for two shared columns the real border rank is nine and the real exact rank is ten, the latter by Serafin’s Theorem 1. Characteristic three is included: the same tape gives border nine although Serafin's exact-rank obstruction gives ten, even over its algebraic closure.

In characteristic two the nine-term first-order identity still holds, but its width is not optimal for unrestricted border rank. This note does not determine the minimum width at first order in characteristic two. The [binary exact rank theorem](../binary-shared-cross-product-all-width/) concerns a different question: exact products with no approximation parameter.

## 3. Prior art and exact verification

The Koszul lower and the complex result are already in Serafin's Lemma 1 and Corollary 3; do not claim them as new. His §7 explicitly leaves the real question. Khoruzhii--Gelß--Pokutta, ISSAC 2026 ([arXiv 2511.10786](https://arxiv.org/abs/2511.10786), [official code](https://github.com/khoruzhii/flip-cpd)), give exact shared cross-product constructions in other regimes; those are not this native first-order result. Direct arXiv, GitHub and December 2026 preprint searches for follow-ons to Serafin, shared cross products, real rank-nine degenerations, and characteristic-three border rank did not find an answer to §7. This is limited search evidence, not an absolute priority claim. All exact lower statements here use either the displayed flattening or cite the prior result explicitly.

Exact replay (Python 3 and the standard library):
    
    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.txt

The verifier enumerates literal trilinear coefficient positions, including zero and second-order tails, instead of random vectors. It also checks the signed Koszul matrix directly over Z.
