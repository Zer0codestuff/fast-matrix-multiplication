# Exact correlated corner: two arbitrary exterior inputs, one spare on each of two vertices

The independent palette capacity in THEOREM.md does not bound correlated
lifts. A sharp next chart is the following. Keep the third physical
axis of length n, and use one reserve slot on each of the other two
axes. Write the lifted trace as

    A' = [A  u(A)]
    B' = [B + D(B)   v(B) ; w(B)^T  β(B)]
    C' = [C ; z(C)^T].

Here u and z are arbitrary fixed linear maps from n-by-n inputs to
n-vectors; D,v,w,β may depend linearly on B. In particular B's core
map is permitted a compensating change D. Write

    u(A) = Σ_k U_k A[:,k],
    z(C) = Σ_j V_j C[j,:]^T.

Testing A with only column k nonzero and C with only row j nonzero
gives the complete linear condition on the third encoder:

    D_kj I + w_j U_k + v_k V_j^T + β V_j^T U_k = 0

for each k,j and each B basis input. Conversely these equations are
sufficient by bilinearity. Unlike a generic nonlinear continuation,
the full third-encoder freedom can be found with one linear solve.

## Exact structure of a corner correction

For a fixed B direction with β≠0 the equations say

    (V_j^T + (w_j/β)I)(U_k + (v_k/β)I) = μ_jk I,
    μ_jk = (w_j v_k)/β² − D_kj/β.

If some μ is nonzero, both factors in that entry are invertible.
Fix its U factor. Every shifted V factor is a scalar times its inverse
(the scalar may be zero). Fix its V factor to see that every shifted U
factor is a scalar times the same invertible U matrix. Thus there is a
common inverse pair S,S^−1. If all μ vanish, the collective images of
the shifted U factors lie inside the common kernel of the shifted V
factors. These cases are exhaustive; no assumption on diagonalizability
or on the field size is needed.

If β=0, quotient the equation by the scalar matrices. The remaining
condition is w_j[U_k]+v_k[V_j^T]=0. When both row vectors w and v are
nonzero, every projected U and V lies on one common line (possibly
zero); choose k,j with nonzero coefficients to see this. If just
one of w and v is nonzero, only the associated projected family must
vanish. The remaining scalar equations then determine D.

## An integer inverse-pair compiler

For any unimodular S, column p and row q, take

    A' = [ A, S A p ],
    C' = [ C ; q C S^−1 ],
    B' = [ B − β(B) p q, 0 ; 0, β(B) ],

with β any integer linear form. The extra triangle contributes
β(B) q C S^−1 S A p; the core correction subtracts precisely the same
trace. This works over every ring for which the displayed integer
unimodular matrices are used as coefficient encoders. The proof uses
no commutation of data matrices: S^−1 S collapses before taking the
trace. If p,q,S,β have rational entries instead it gives the same
statement over Q.

This is generically nonphysical. The map A→S A p can mix rows, and
the compensating corner uses the third exterior edge at the same time.
It cannot be justified by deleting all outside triangles.

For a fixed p,q, source A or C factors can be made zero by linear
constraints on S, even though C initially contains S^−1. In trace
coordinates an A factor with core coefficient matrix H and exterior
column a pulls back to H+(S^T a)p^T. Thus H must be −b p^T
and the constraint is S^T a=b. The C factor with core K and exterior
row coefficient c^T pulls back to K+q^T(S^−1 c)^T. When K=−q^T d^T,
the condition is S d=c. The two sides can therefore be searched
together by linear consistency and an invertibility test. Once S,
p,q are fixed, each B factor with nonzero corner-minus-core coefficient
specifies at most one β that would zero it. This is a finite
projective-deletion search for a fixed choice of source rays.

The exact fixture verifies all coefficients of selected inverse-pair
lifts over Z with a classical parent and over Q with a pinned
130-product 5-by-6-by-6 parent. It is an alternative compiler family,
not an ordinary-square record.
