# Nine original products must change, even over the complex numbers

Fix the A255 ternary 313-product algorithm for ordinary 7×7×9 matrix multiplication. Over any characteristic-zero field, every sum of at most eight selected original products has tensor rank equal to the number selected. In particular **any 312-product algorithm must change at least nine original products**. Equivalently, a 312 scheme cannot share 305 original rank-one tensors, even after reordering products and rescaling their factors.

A term includes both input factors and its output weights. Rewiring a previously computed scalar product to different output entries can therefore count as a term change; the theorem does not require nine entirely new input-side multiplications.

There are 2,087,706,718,701,747 eight-element subsets, and 2,143,556,435,638,528 nonempty subsets through size eight. The proof classifies the possible minimal supports; it does not individually test quadrillions of subsets. It does not exclude a 312 algorithm, an equivalence outside the fixed comparison, or a path through rank-preserving moves. Separately, [the binary theorem](EIGHT.md) forbids even eight *parity* changes in a 313-to-312 integer rewrite, a different and stronger retention condition for that coefficient ring.

## Enumeration

The [seven-label proof](SEVEN-SIGNED.md) handles all smaller supports. In a minimal compressible set every label must belong to a dependence in two factor families. Search in two overlapping classes:

* When a complete eight-circuit occurs in a factor, check the other two modes on that support. Every rational circuit has a binary circuit inside it. If that seed stays dependent, the full support equals the seed. Otherwise contract the independent seed by exact integer elimination, clear denominators and normalize quotient directions to primitive integer vectors. The remaining labels form a quotient circuit. Recursing with the reduced size budget, expanding proportional labels and testing each seed-member deletion finds every signed circuit. For an original eight-circuit, when both remaining mode families are binary independent they are also rational independent, so the support can be rejected immediately. All other eligibility tests in this branch use rational elimination. This yields 936 distinct incidence candidates, all certified by exterior minors.

* Otherwise all incidence is supported on circuits of length at most seven. The complete signed inventories through seven are 160,517, 66,365 and 80,733. Use the same circuit intersection, incomplete-set extension and final union closure as in the [binary proof](EIGHT.md), this time with the signed inventories. A seven-set T can be extended by a missing label i only when there is a known circuit through i in two modes with all its other labels in T. This criterion applies to the present class; the first screen handles any required eight-circuit. The short screen finds 11,944 distinct supports. Binary minors certify 11,904 via ordinary exterior maps and 30 after projection. A signed minor certifies one more. Nine remain.

The signed full-circuit fixture deliberately starts with two distinct integral vectors that become equal modulo two. Its eight-term circuit has a relation with both odd and even coefficients, exercising the deep quotient branch. The independent small-fixture checks compare the search with direct exact elimination.

## Six matrix-space certificates

For six remaining supports, slice in a mode of dimension d=6. The six flattened slices are independent; [the separate audit](eight-signed-audit.json) checks this natively. If seven dyads suffice, the slice space U lies in a space V of dimension at most seven spanned by rank-one matrices.

If V=U, rank-one slices span U. Otherwise choose a rank-one basis of V and normalize the basis elements outside U to have the same image in the 1-dimensional quotient. Fix one of these, xyᵀ. Then U is spanned by its rank-one slices and differences of outside basis elements with xyᵀ. Such a difference has rank at most two. If it has rank two, its column space contains x and its row space contains y.

The verifier overestimates this span. For a slice with exact native coefficient support J, writing the matrix as B_J diag(c) W_Jᵀ gives rank at least rank(B_J)+rank(W_J)−|J| by Sylvester's inequality. Its columns and rows lie in the native B_J and W_J spans. The admissible slice-parameter vectors lie in the common kernel of the factor coordinates outside J. Empty exact-support strata are excluded. For one-dimensional strata, the auditor computes the matrix and its spaces exactly. First test whether the retained strata of potential rank at most two span U. If they do, allow all potential rank-one parameter spaces unconditionally and add rank-two spaces only when their possible column and row spaces have a common nonzero vector on each side. The implementation searches all increasing choices that raise the current linear span. For each of these six supports the upper estimate still fails to span U. See [the six certificates](eight-signed-incidence.json).

## Two substitutions

If an original factor is a coloop in one mode, a replacement must have a factor outside the span of the other original factors. Map that replacement factor to zero, fixing the other original factors in that mode. Project one opposite mode to kill the removed original term. Any seven-term replacement would now give the fixed projected residual in at most six terms.

* On (21,49,116,156,177,195,263,269), the seven-term residual has a projected exterior matrix of rank 13 with per-product cap two, hence rank at least seven.
* On (2,49,177,253,254,258,270,272), eliminate slot 272 this way. The seven-term residual maps onto ordinary 2×2 matrix multiplication. The code checks every native factor dependency and all signs against Strassen's terms. Its rank is at least seven by the classical 2×2 multiplication lower bound.

See the [exterior substitution](eight-signed-substitution.json) and [Strassen substitution](eight-signed-strassen.json). Slot numbers throughout are zero-based.

## The final 5×5×5 packet

The last possible support was (21,238,247,253,260,261,269,274). Its [eight explicit 5×5×5 rank-one terms](last-packet-5x5x5.json) are small enough to use without the rest of the census. Here is a separate short obstruction. Choose a factor to index matrix slices M_t. Write A_t=M_t M_z⁻¹ for an invertible reference slice. A seven-term decomposition would give

    A_t = B D_t C,       BC = I₅,

with B of shape 5×7, C of shape 7×5 and D_t diagonal. For this representation first choose generic z avoiding the finitely many zero coefficient forms, and normalize the summands using their z coefficients. Fewer terms can be padded to seven by splitting a nonzero term. Set I₇−CB=VW with V of shape 7×2 and W of shape 2×7: CB is an idempotent of rank five. Since the D matrices commute,

    [A_x,A_y] = L_y R_x − L_x R_y,
    L_t = B D_t V,     R_t = W D_t C.

If this commutator has rank four, its row space is exactly row(R_x)+row(R_y), and row(R_x) has dimension two. Every right-kernel vector for a rank-four commutator with x fixed must therefore lie in the same three-dimensional nullspace of R_x. Equivalently, any four columns of the adjugates of four such commutators are dependent; if a commutator has rank below four its adjugate is zero. This condition is polynomial after clearing det(M_z) denominators. A hypothetical decomposition forces it for generic z and therefore for every z with invertible M_z, including our chosen z.

The [independent integer verifier](last_packet_exact.py) uses a reference with determinant −84. Its four commutators have rank exactly four. Primitive adjugate columns yield four right kernels whose first four coordinates have determinant **−42,442,374,366,944,640**. They cannot lie in a three-dimensional space. This rules out seven terms, without a finite-field lift, a numerical optimizer or an assumption on denominators. The eight original terms attain the certified rank. In fact this one packet also has complex border rank eight: replace each normalized matrix by M_t adj(M_z), take the indicated fixed cofactor columns before primitive rescaling, and multiply their four-row determinant by det(M_z). This polynomial vanishes for every rank-at-most-seven tensor and is nonzero on the packet. No all-subsets border-rank claim follows. The [exact integers](last-packet-exact.json) can be checked with standard Python.

## Replay

From this directory use Python 3.10+ and a C++17 compiler:

    python3 -B replay_bundle.py

The replay compiles the local helpers, reruns the complete signed and binary proof stages and compares the parsed results against their saved JSON. It never writes to the original 313 factors. The complete source hash is 3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef. The algorithm itself separately passes the repository's 194,481 integer coefficient tests.
