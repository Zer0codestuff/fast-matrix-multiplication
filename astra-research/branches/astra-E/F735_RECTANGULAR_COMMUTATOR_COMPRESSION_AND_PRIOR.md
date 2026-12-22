# F735. Rectangular simultaneous Strassen compression; exact F730 provenance and optimum

Private structural checkpoint. The F730 8×7 matrix pencil is **not a new bounded-rank family**. It is the b=7 instance of Huang–Landsberg, *On Linear Spaces of Matrices of Bounded Rank*, published version doi:10.1007/s00029-026-01137-x, §9 displayed matrix (20), after transpose, row and column permutations, and a restriction of the variables. F730 uses this public family on a different explicit triangular masked tensor and gives a unimodular all-field certificate. A useful way to recognize and optimize the application is via simultaneous commutator compression.

## 1. Rectangular Strassen compression (elementary proof)

Let T have equal paired leg dimensions N and an invertible contraction T_0 along the remaining leg, and normalize S=T(A*)T_0^(-1)⊂End(K^N) so I∈S. If geometric border rank≤N+s, then for every Z∈S, the entire commutator space [Z,S] sends a **common** input subspace of codimension≤s into a **common** output subspace of dimension≤s.

In an exact rank-r sum with invertible reference, write S as U D(x) V with UV=I and D(x) diagonal; a generic choice of reference contraction has all scalar diagonal weights nonzero and they can be absorbed into the factors. If a desired reference has zero weights, take a generic perturbation and use the closed condition below. Set E=I_r−VU; rank E=r−N≤s. For Z=UD(z)V,

    [Z,UD(x)V] = −UD(z) E D(x)V + UD(x) E D(z)V.

The first term always has image in im(UD(z)E), and the second kills ker(ED(z)V). This gives the asserted compression. The existence of such input/output subspaces is closed by the projective product of the two relevant Grassmannians (extend or shrink to dimensions exactly s and N−s where needed). Thus it persists under border degeneration in the open set where the fixed reference contraction is invertible, and under the perturbation above.

Consequently any n×m array of blocks from [Z,S] has rank≤(m+n)s: restrict the direct sum of its m input spaces to the common subspace, and the output then lies in the sum of n copies of the common image. A rectangular block witness of rank h proves

    border rank(T) ≥ N + ceil(h/(m+n)).

This makes explicit the shared support spaces implicit in the usual proof of the one-commutator rank≤2s bound. No claim is made that general commutator methods or compression spaces are new.

## 2. A 6×6 all-field certificate for F730

For the unnormalized paired-slice matrices on T_1 write A=E11,B=E12,C=E21+E33,D=E13+E22. The reference F=A+C+D is unimodular. The unnormalized commutator representatives (right-multiply the normalized commutators by F) are

    P = D F^(-1) A − A F^(-1) D = [0  0 -1; -1  0  0; 0 0 0],
    Q = D F^(-1) B − B F^(-1) D = [0 -1  1;  0 -1  0; 0 0 0].

The 3×2 block array [0 P; Q 0; −P Q] has first two rows per block-row as a 6×6 matrix of determinant +1. Tensoring with I_t gives rank 6t; take m=2,n=3 and N=3t to recover 4t+ceil(t/5). For a mixture of t−v unmodified and v coupled cells, the same array on a core cell (delete the last coordinate) has rank 4 with a unit minor. Thus N=2t+v and h=4t+2v give ceil((14t+7v)/5). This numerical certificate is independent in form from the 21×21 minor in F730, and avoids any subtlety about generic matrix pivots.

A single commutator using P+Q has rank2 on both types of cell (unit 2×2 minor supported on the first two columns). It gives 3t+v for all v.

## 3. Exact relation with the public family and optimum for that family

A rectangular form of the Huang–Landsberg §9 extension is, with X a n×m matrix of linear forms, scalar linear forms c,d,

    [ c I_n    0       X    ]
    [   0    c I_m   d I_m  ],
    [ d I_n   −X       0    ]

where block row sizes are n,m,n and block column sizes n,m,m. Rank is at most m+n by the Schur identity. The m=2,n=3 displayed F730 form takes X=[0 a; b 0; −a b], which is the signed/reordered transpose of the public matrix (20) for b=7. In particular no priority is claimed for the pencil or its construction.

When one plugs a tensor's slice matrices into this auxiliary pencil and the c contraction T_0 is invertible, block elimination gives

    (m+n)N + rank of an n×m block matrix
               with blocks ±(D T_0^(-1) X_ij − X_ij T_0^(-1) D).

This is exactly the block commutator measure above. The dimension bounds extend from the dense open of invertible c contractions to all embeddings, since the total flattening minors are polynomial in the coefficient substitutions.

For any reference and generator on a coupled T_1 cell, all normalized slices preserve the original two-row core output subspace, and induce scalar maps on its one-dimensional quotient. Therefore all commutators have image in this two-dimensional core. Their n×m block array on that cell has rank≤min(2n,3m). On an unmodified core cell the cap is 2 min(n,m). Thus for t−v core and v coupled cells, the best additional unrounded contribution from this entire pencil family is at most

    max_(m,n>0) [(t−v)·2 min(m,n) + v·min(2n,3m)]/(m+n)
      = max(t,(4t+2v)/5).

The maximum is at n/m=1 or 3/2 by the piecewise-linear-over-linear formula; both optima are attained by the verified witnesses of §2. Hence this family's strongest rounded result is exactly max(3t+v,ceil((14t+7v)/5)). For full unmasked ⟨2,2,t⟩ (v=0), this entire family cannot beat the standard 3t. No assumption about an optimal general linear flattening is made.

## 4. Non-split pattern and nearby public rank-four pencils

The triangular tensor is not just the unmodified core plus an uncoupled scalar c action in disguise. Normalize by F=A+C+D. The quotient by the two output core channels is the scalar character taking value 1 on C and 0 on A,B,D. This invariant quotient does not split: any putative invariant lift of w for this character must be killed by D, but the top row of D F^(-1) is (0,0,1), forcing w=0. For width t this argument holds componentwise and excludes a split copy of the dimension-t scalar quotient. Equivalently the normalized algebra has the nonzero radical given by upper maps from scalar channels into core, not the semisimple direct sum of the uncoupled family. Changing an invertible reference does not change the normalized algebra up to the choices of identifications: the new normalized slices differ by the inverse of an invertible member of the same unital algebra, an inverse already in that algebra by Cayley–Hamilton.

Huang–Landsberg Theorem 3.1 rank-four basic cases I and II and their transposes give at most 15t by dimensions. Cases III and IV give at most 16t on T_t at every assignment, not just the finite scout: write their shared 3×3 skew-block shape with blocks X,Y,Z of size 2·3t, use invertible X on a dense open, and the rank is 12t plus the rank of the normalized commutator Y X^(-1)Z−Z X^(-1)Y. In III, X,Y act as scalars on the paired two-dimensional auxiliary copy of each physical scalar quotient, and commute with Z there. In IV all three induced quotient maps are in the same span of I and the single Jordan nilpotent, and commute. So the remaining map lands in the paired core of dimension 4t; for transpose it kills the corresponding invariant subspace instead. This proves neither basic rank-four case reaches the 4.2t slope. Finite modular tests in `F732-public-rank-four-atlas-scout.json` only illustrate these bounds, not substitute for the argument.
