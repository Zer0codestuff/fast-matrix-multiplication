# F809. Exact adjugate classification of two-plane width cuts

Private extension of F808. This classifies all two-by-two cut-plane tests over the algebraic closure, including all small characteristics, before any computation of the determinant polynomial at trial centers. It does not assert availability of good cuts in a length-24 arc.

## 1. Four-by-four paired matrix

Keep the F808 convention S_ij, i.e. contract the two-plane basis on each long leg in the width coordinate. Organize their physical entries into four two-by-two cut-index matrices A,B,C,D:

    S_ij = [a_ij b_ij; c_ij d_ij],    M = [A C; B D].

Thus M is the four-by-four *physical-block partial transpose* of the natural width overlap matrix [A B; C D]. Although each entry is a width contraction, this reshuffling does NOT generally preserve overlap rank; it exchanges the two physical block indices but not the cut indices. The following tests concern M, not [A B; C D]. For any physical center alpha, replace S_ij by S_ij alpha. Then M_alpha = (alpha^T ⊗ I_2) M. The F808 residual is

    K_alpha = [-B_alpha       -D_alpha     0;
                 C_alpha        0         A_alpha;
                 A_alpha+D_alpha C_alpha   B_alpha].

Write ptr(E)=E_11+E_22 for the sum of the two physical diagonal blocks of a four-by-four matrix. The following identity is polynomial over Z:

    det K_alpha = (det alpha)^2 · det ptr(adj(M) (adj(alpha)^T ⊗ I_2)).

In particular the degree-six condition of F808 is a known quadratic factor times the determinant of an explicitly linear two-by-two pencil in the four alpha coordinates.

## 2. Derivation, including the singular case

First work universally on the open chart where M and alpha are invertible. Introduce a two-vector v. The three block equations for (x,y,z) in ker K_alpha are the elimination of v from

    M_alpha (x,y) = (v,0),    M_alpha (z,x) = (0,-v).

To compare determinants, write these as a square 8-by-8 system in x,y,z,v. Eliminating v first has unit pivots and leaves K_alpha up to sign. Alternatively make the two x copies independent, adjoin their equality, and eliminate the two independent pairs by M_alpha. The two determinants cost (det M_alpha)^2; the residual is ptr(M_alpha^(-1)) on v. All reorderings are of even-sized blocks, and at M=I_4, alpha=I_2 the sign is positive (over Q). Then use

    M_alpha^(-1) = adj(M) (adj(alpha)^T ⊗ I_2) / ((det M)(det alpha)),
    det M_alpha = (det alpha)^2 det M.

This gives the identity over the universal fraction field. Both sides are integer polynomials, so this is the same identity after every specialization, including singular matrices and characteristics two or three.

## 3. Complete geometric criterion

Since alpha -> adj(alpha)^T on two-by-two matrices is linear invertible in every characteristic, the pencil ranges over the span of the four 2-by-2 cut-index blocks of adj(M). Some invertible center gives an invertible residual if and only if that span contains an invertible two-by-two matrix over the algebraic closure. In detail:

* If rank M = 4, the criterion ALWAYS holds. A linear space of singular 2-by-2 matrices has a common kernel or common image: choose one nonzero rank-one map, and every other rank-one map must share one of those factors (else their sum is invertible); mixing the two types violates the same pair test. But a common kernel of all four blocks would give a kernel in M^(-1), and a common image of all four would put its image in a proper two-dimensional space.
* If rank M = 3, write adj(M)=u v^T; u and v are its right and left null lines, respectively. Split each into its two physical components of size two. The criterion holds exactly when both two-by-two component matrices [u_0,u_1] and [v_0,v_1] are invertible. Indeed the four pencil blocks are u_i v_j^T. If either pair is dependent all combinations are singular; if both independent they span all four matrix units after changing bases. In other words, both null lines have tensor rank two in physical ⊗ cut coordinates.
* If rank M ≤ 2, the adjugate is zero and all tests fail.

The restriction to invertible centers is harmless: a nonzero polynomial is nonzero somewhere on their dense open locus after passing to the algebraic closure. Over small base fields a point may require an extension; the border test is geometric anyway.

For r=24 at t=8, any four distinct generically independent-as-pairs terms whose actual Grassmann cut limits meet this criterion would already contradict r via F808. In particular full partial-transpose rank four suffices, without constructing a center, and rank three can still suffice. The F808 exact coalescence example has both overlap ranks zero for every cut, so this does not remove the need for an argument particular to minimal budget / genuine physical arcs.
