# F873. Fixed ambient projection gives a global Steiner interface for the native Koszul coker

Private structural bridge for F872, not a rank lower. It gives a global fixed coefficient presentation upstairs, without assuming the pushed rank-two width blocks split in an actual deformation. No assertion yet that the determinant denominator or normal eigenline can be extracted from the paired Quot in this presentation.

Let A be four-dimensional, choose a fixed rank-two short point o in P(A), and let π:Bl_o P(A)→P(A/ko)=P² be projection (a P¹-bundle). Pull back Q and U=Λ²Q from P³. Let C_T be the actual coker of K_T:Q⊗B*→U⊗C for the entire approximating full-width tensor over the DVR. K_T is injective as a sheaf (native invertible on a dense open), including after specialization. Its determinant hypersurface is disjoint from o because the native point is rank two. Consequently the exceptional divisor does not affect the coker, and its projection is finite, including for the native special fiber, of degree 2t on generic projected directions with multiplicity.

## 1. Compute the exact relative pushforwards

On a fiber P¹, Q≅O(1)⊕O², U≅O(1)^2⊕O, Q(-1)≅O⊕O(-1)^2; all first direct images vanish. Globally, if the running rank-two subspace of A is S=ko⊕O(-1) on P², then

    π_*Q = A⊗O,
    π_*(Q(-1)) = det S = O(-1),
    π_*U = (Λ² A⊗O)/O(-1).

The first assertion follows pushing the universal Euler sequence and the vanishing direct images of the relative O(-1). For the second, the restriction Q(-1) has its canonical section line coming from the two-dimensional span S: on each fiber, Q is the line quotient S/line plus A/S, so the first summand tensored by relative O(-1) is det S and the quotient is fiberwise acyclic. The inclusion into Λ² A from 0→Q(-1)→Λ² A⊗O→U→0 is the determinant of S, i.e. [v mod o]↦o∧v with the constant o chosen. Pushing gives the third assertion.

The map on π_*Q→π_*U is induced by the CONSTANT unprojected degree-one Koszul map

    K_T^raw:A⊗B* → Λ² A⊗C.

Indeed a literal global section q∈A maps to sum c_i⊗(a_i∧q) after quotient by the single determinant line. The native K_T^raw injective follows already from any invertible projected K_T point: if its raw image is zero then at every such point the corresponding q vectors are in the projected kernels of A→Q; their intersection as the centers vary in a dense open is zero. Thus in an approximating family a unit minor of this constant map exists and its cokernel W_R is a free R-module of rank 4t, with no width preservation asserted. More explicitly the ranks are 8t and 12t for its two constant spaces.

Exactness of pushforward and cancellation of this constant image yield

    0 → O_P²(-1)^(2t) → W_R⊗O_P² → π_* C_T → 0,

where the first map evaluates (o∧v)⊗C modulo K_T^raw. It injects as a sheaf (and is a subbundle because π_* C_T is locally free by the fiberwise constant cokernel length and flat base change). This is an actual fixed-line-bundle Steiner frame, with every nonconstant entry linear in the projected point. In particular controlling this presentation is preferable to assuming π_* C_T itself has a constant-width decomposition.

## 2. What it buys and what it does not

At the native special point π_* C_T is the direct sum across widths of π_* O_D(3,0), each rank 2 with c1=2,c2=3. In the actual family only W_R and the two linear framed source bundles are trivially controlled. The image of H/im K inside C_T, and its true paired counterpart, can be pushed into this fixed frame. Away from the hypersurface their support is zero automatically. The normal coordinate along the projection is now intrinsically the action of O(1) (not separately chosen x,y,z charts), so future extraction of a projected determinant curve/eigenline could be phrased entirely in this frame.

This has not constructed the needed rank-half integral splitting or the degree-eight projected hull. In particular a generic deformation of the Steiner map can intertwine all native width labels; taking an arbitrary rational block trivialization and claiming its denominator has bounded global degree remains invalid. The missing step is to derive the eigenline and its genus/cycle data from the actual paired submodules in this fixed presentation. No new upper/lower rank asserted.
