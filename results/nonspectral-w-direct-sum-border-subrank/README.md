# A nonspectral upper bound for W direct sums, resolving the first disjoint-triangle case

Independently reviewed theorem, 2026-12-28. All tensor spaces below are over C and limits are ordinary Euclidean limits, equivalent to Zariski border restrictions here. No ordinary MM exponent claim.

**Prior gate.** Ganz, [Graph Tensors and the Complexity of Geometric, Partition and Analytic Rank](https://hexagonmath.org/pdf/2612.04195v3), Question 10.4 p.83, explicitly leaves open Qbar(W directsum W)=2 vs 3 and the general direct sums of triangles: its spectral upper is 3*2^(-2/3) times the number of copies. It specifically notes that exact linear growth with coefficient one would require a nonspectral invariant. Chang–Gesmundo–Zuiddam [arXiv:2604.19872v1](https://arxiv.org/html/2604.19872v1), §3, also leaves open strict superadditivity of the border subrank of products of local commutative algebras. The 3-leg W tensor is equivalent to the multiplication tensor of the local dual-number algebra. Dec 28 Cui [hexagon:2612.10002v1](https://hexagonmath.org/2612.10002v1) concerns realization of excess sequences of arbitrary tensors, not this explicit W family. Repeated arXiv/hexagon/GitHub searches for W, dual numbers, tangential rank, border subrank, direct sum yielded no newer equal-scope bound. Symmetric-restriction results do not prove an upper against independent maps.

## 1. Statement

Let W_l be the l-leg tensor (l>=3) with exactly one index 1 and all others 0, and let T=W_l^{directsum m}, m>=1. Then

    m <= Q(T) <= Qbar(T) <= floor((2*l+1)*m/(2*l-1)).       (1)

In particular Qbar(W_3 directsum W_3)=2, settling the specific smallest open triangle case. For l=3 the upper is floor(7m/5), improving the cited spectral coefficient about 1.88988. For l>=m+1 the bound (with l>=3) gives exact additivity m. We do NOT prove exact additivity for every m at l=3 or resolve all graph tensors; the general remaining gap is explicitly open. The stronger coefficient is for direct sums, not Kronecker powers. It is not a bound from an asymptotic spectral point.

## 2. Three-leg strip lemma

Suppose a sequence of restrictions of W_3^{directsum m} to q-dimensional legs converges to D_q, the unit tensor. In covector notation, its bilinear product after identifying output with the dual of the third leg is

    T(x,y)=P_0 (A x .* B y) + P_1 ((A' x).* (B y) + (A x).* (B' y)),

where A,A',B,B' are m by q, P_0,P_1 are q by m, and .* denotes entrywise product. All arrays depend on the sequence index. The third base matrix is P_1^T (the base vector pairs with either other radical). We may make P_1 have column rank m, if q>m, by arbitrarily small perturbations preserving convergence of T; below we can keep all base A,B matrices fixed while perturbing P_1, A',B'. The perturbations can be arbitrarily tiny relative to the actual other array norms.

Assume there are bounded vectors x in ker A, y in ker B, converging to x_*,y_* with respective nonempty supports I,J of cardinalities a,b. Contracting both gives zero exactly, so D_q(x_*,y_*)=0 and I,J disjoint. Since T(x,.) and T(.,y) have image in L=im P_1, and converge to the diagonal multiplication maps for x_*,y_*, any limiting L contains E_I+E_J, so a+b<=m. We can pass to a subsequence on which L converges. Perturb only A',B' so all coordinates of r=A'x and s=B'y are nonzero: this can be done without changing kernels, limits of x,y, or T. This requires x,y nonzero, as follows from the asserted nonempty limiting supports. Changing P_1 arbitrarily slightly to full rank before choosing L is harmless.

Rescale the specific vectors T(x,e_i), i in I, and T(e_j,y), j in J, by the nonzero limiting entries (x_*)_i, (y_*)_j. They converge to e_i and e_j respectively. Equivalently, rescale the corresponding basis columns of B and A by those constants, respectively, in the formulas below; these fixed nonzero scalings preserve that the limiting tensor has nonzero diagonal only (and change the appropriate diagonal values by nonzero constants). For clarity denote the rescaled input basis columns B_i, A_j below; the same rescalings are used in every subsequent bilinear contraction. Write

    H_I = diag(r) B_I,    H_J = diag(s) A_J.

Their P_1 images have independent limits. Complete H=[H_I,H_J,H_L] to an invertible m by m matrix such that P_1 H has a bounded limit of rank m. This is possible by choosing an orthonormal completion to the actual first a+b columns inside im P_1 and taking its unique preimage; extract a convergent subsequence of completion vectors. Let lambda be any sequence of bounded output linear functionals annihilating im P_1 and with chosen limit in its annihilator (orthogonal projection gives such a sequence). Set Q_j=lambda(P_0 e_j).

For all the outside labels C=[q] setminus (I union J), define

    U=H^-1 diag(r) B_C,   V=H^-1 diag(s) A_C.

These matrices tend to zero: their P_1 H images are T(x,e_C), T(e_C,y), with zero limits, and P_1 H has uniformly bounded left inverse. No assumption on H itself or its inverse norms is made.

The contraction of T by lambda on output is exactly A^T diag(Q_j) B, since its radical output terms vanish. Form the symmetric m by m matrix

    K=H^T diag(Q_j/(r_j s_j)) H.

Write [I,J,L] for its three consecutive block coordinate sets, where the last has size h=m-a-b. Its J,I block equals the contraction on A_J,B_I and hence tends to zero (disjoint labels). The contractions J,C and C,I likewise tend to zero, and its C,C contraction is V^T K U. Subtract the bounded row/column combinations V_J^T times the J,C contraction and the C,I contraction times U_I, adding their common overlap V_J^T K_JI U_I. The result is literally

    V_I^T K_IJ U_J
      + (V_I^T K_IL + V_L^T K_LL) U_L
      + V_L^T K_LJ U_J.                                    (2)

The first term tends to zero because K_IJ=K_JI^T tends to zero and U,V are bounded. The last two terms are a sum of two matrices of rank at most h, even when individual entries diverge. The entire result tends to the limit contraction on outside labels C. By closedness of the rank <=2h locus, that limiting diagonal matrix has rank at most 2h.

Consequently, if there is an output annihilator lambda limit with d_C nonzero diagonal coefficients on C, then

    d_C <= 2(m-a-b).                                       (3)

For any actual q-dimensional diagonal limit with im P_1 dimension m, a generic functional of the limiting annihilator has support on at least q-m labels outside I,J. Indeed it vanishes on I,J, and its subspace has dimension q-m, which cannot be supported on fewer coordinates. A finite union of proper coordinate hyperplanes does not cover this annihilator over C. This gives d_C>=q-m.

In the 3-leg problem take q>m and choose nonzero vectors in ker A, ker B whose limits have supports at least q-m: pass to limits of their kernel subspaces (each dimension at least q-m), choose generic vector in each limit, and lift via convergent orthonormal bases. This gives a,b>=q-m. From (3), writing d=q-m, obtain d<=2(m-2d), i.e. q<=7m/5. This already resolves the explicitly open W_3 directsum W_3=2 case, including border limits. The lower m holds by selecting one rank-one coordinate per summand.

## 3. Higher arity block grouping WITHOUT a loss of label capacity

Let l>=4 and suppose the analogous q-diagonal limit exists for W_l^{directsum m}, q>m. In each original leg, the base vector/contraction matrix has m rows (one base coordinate from each W copy), so its kernel has dimension at least d=q-m. Take convergent kernel subspaces of fixed dimension d simultaneously, choose a vector in each limiting subspace of support I_i of size >=d, and bounded lifts x_i in the actual kernel. Any simultaneous contraction along two actual base kernels is zero, because each W term has only one radical factor. In the limit each pair of limiting supports I_i,I_j is disjoint. In particular l d<=q.

Group l-2 legs into one block B, retaining one leg A and one leg output. On B apply a linear covector injection from the q-label space to the tensor product of its original q-label spaces. For a label j in I_i of one of the grouped legs i (at most one by disjointness), map e_j to the product with the i-th factor x_i/(x_i)_j and all other factors e_j. For labels in no grouped support use e_j in every factor. Denominators are bounded away from zero after deleting finitely many sequence terms. Because at least two legs are grouped, diagonal contraction of each product under the original unit tensor realizes the same label e_j exactly (including for j in a grouped support). The whole injection is bounded, so the resulting tensor still tends to D_q. The grouped base coordinate matrix has each e_j in its exact kernel for j in the union of grouped supports: the base tensor is the product of all base factors, and one selected factor lies exactly in its kernel. Thus its kernel contains a vector with support b>= (l-2)d and that exact support at all indices. The retained A kernel supplies support a>=d.

On each of the m summands, grouping W_l across three blocks produces W_3 after identifying the group's base vector (all zero indices) and its radical vector (sum over one index 1), which are independent. Composing with any grouped restriction gives precisely the three-leg strip model, with the grouped B base as above. The proof of §2 works for arbitrary such maps, including rank-deficient bases and kernels larger than d; perturbations never change A or B. Applying (3) and d_C>=d yields d<=2(m-(l-1)d), or (2l-1)d<=2m. This is (1). As before exact lower m is trivial. All limits and basis choices are finite-dimensional; there is no restriction to monomial maps or diagonal weights.

## 4. Exact controls

verify.py checks the full matrix subtraction identity (2) for independent integer blocks, its rank bound after K_IJ=0, exact W tensor split/grouping and kernel-injection relations, and integer frontier inequalities. These are finite checks of a mathematical proof. Run bash replay.sh. Independent hostile proof reviews and exact coefficient replay passed (byte-identical). 
