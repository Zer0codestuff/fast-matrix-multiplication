# C959 — A quadratic-product lower bound on width-two expanding masks

**Candidate requiring independent proof audit.** Let G be a balanced D-regular bipartite graph on N physical vertices per side, E=ND, and let (lambda) be the second (centered) adjacency singular norm. Suppose (D	oinfty), (lambda/D	o0) (in particular literal affine incidence (D=Q,N=Q^2,lambda=sqrt Q)). Then any **formal quadratic tape** for the usual width-two masked product over any field needs
[
                   Q_{m formal}(T_{G,2})ge E+(3/2-o(1))N .
]
An explicit upper (E+2N) is the classical width-two Winograd rearrangement; ordinary bilinear rank respecting the original split is at least (E+3N-O(N/sqrt D)) by the already independently audited B/C957 bound. This new lower is for products of *mixed affine-linear forms* with linear decoding, under formal polynomial identity. It is not a bound for unrestricted depth, and in (mathbb F_2) it does not automatically cover merely functional agreement (squares and linear forms may coincide as functions). Affine offsets and linear output operations do not change the proof: take their homogeneous degree-two parts. Over fields of order >2, degree in each individual variable is at most 2, so if relevant functional equality implies formal equality.

## 1. One common gate-arm assignment for every zero-lane plane

Let q be the number of degree-two product gates and (s=q-E) their excess. Write the homogeneous formula (f=W(ell_i m_i)_i), with rank W=E by independence of the target quadratic edge polynomials. Work over the algebraic closure, a permissible direction for lower bounds on a formal tape. Set at left vertices ((x_i,y_i)=(A_{i0},A_{i1})), at right vertices ((x_j,y_j)=(B_{j1},-B_{j0})). The target, up to minus sign, is the graph bracket (x_i y_j-x_j y_i) as a **quadratic form of the combined variables**. For every lane line p in the projective line, the (2N)-dimensional subspace (L_p={(x_i,y_i)=u_i p	ext{ at all vertices}}) has zero target.

Accordingly the gate polynomials restricted to (L_p) span at most s dimensions: their evaluation vector belongs to (ker W). Their common affine zeros have a component of dimension (ge2N-s) by the dimension theorem for homogeneous affine equations. Since each equation is a product of two linear forms, the zero set is exactly a finite union of linear spaces, one for selecting one vanishing arm of each gate. Thus for each p some arm selection has rank at most s on (L_p). For any fixed selection the rank cap is a Zariski-closed subset of (mathbb P^1) (homogeneous minors in p). Finitely many such closed loci cover the irreducible projective line. Therefore **one fixed selection** satisfies the rank cap on every p. Let Z be the annihilator of these chosen arms in the full (4N)-dimensional combined input. All gate products vanish on Z; the target vanishes on Z. For every p,
[
                 dim(Zcap L_p)ge2N-s .
]

## 2. A large physical two-lane subspace in one original side

Call a vertex active if its coordinate map (M_i:Z	omathbb F^2), (zmapsto(x_i(z),y_i(z))), is nonzero. Every edge gives (M_i(z)wedge M_j(z)=0) identically on Z.
- If (M_i) has rank two, for every (z_0inker M_i) take two (z)'s with independent (M_i(z)) and evaluate the edge at (z+z_0). This forces (M_j(z_0)=0), so (M_j=L M_i) and (vwedge Lv=0) for all (vinmathbb F^2). Testing basis and sum makes L scalar, including in char 2. At an active neighbor it is a nonzero scalar.
- If both endpoint maps have rank one, their image lines must coincide; otherwise a product of nonzero linear forms would vanish identically over an infinite field.

Thus each connected component of the **induced active graph** is either rank one with a common fixed lane line, or rank two with every map proportional to one rank-two map. For generic p avoiding all fixed rank-one lines, every element of (Zcap L_p) is determined by one scalar from each rank-two component. The number of rank-two components is therefore at least (2N-s). We may suppose (sle(3/2-delta)N) for a fixed arbitrary (delta>0); otherwise the desired asymptotic statement already holds. There are then (>N/2) rank-two components.

Represent every rank-two active component by one vertex; the representatives form an independent set, and any mixed component gives a choice of left or right representative. For any no-edge sets (X,Y) on opposite sides, centered mixing gives (|X||Y|le (lambda N/D)^2=o(N^2)). Therefore the representatives cannot be chosen balanced; choosing all mixed representatives toward the minority side shows that its maximal possible count is (O((lambda/D)^2N)). At least (N/2-o(N)) of the rank-two components thus lie wholly in one physical side, each a singleton (no same-side edges). Each such singleton has no neighbor in **any** active vertex on the other side; otherwise it would not be a singleton of the induced active graph. Another mixing application shows that the whole other active side has only (O((lambda/D)^2N)) vertices.

Assume the dominant side is A, without loss by graph transpose. For every p the projection of (Zcap L_p) to the opposite physical side has dimension at most its number of active vertices, since each site is in the one-dimensional line p. Thus in A, for every p, the physical subspace (U_p={u:uotimes pin Zcap A}) has dimension (ge2N-s-O((lambda/D)^2N)). Intersect two such (U_p)'s for independent p. The resulting physical U, of codimension
[
                    ale2(s-N)+O((lambda/D)^2N),
]
satisfies (Uotimesmathbb F^2subseteq Zcap A). In particular (ale(1-delta)N) for the assumed s and large D.

## 3. Robust restricted-input bilinear rank

**Lemma.** For any fixed (eta>0), any physical row subspace U of codimension (ale (1-eta)N), let (e_U) be the output dimension of the restriction of (T_{G,2}) to (A=Uotimesmathbb F^2), with B unrestricted. Then
[
 R(T_{G,2}|_{Uotimesmathbb F^2})ge e_U+3N-a-
 O_etaig(N(D^{-1/2}+(lambda/D)^2)ig).
]
Proof adapts the already audited [regular Schur full-lane method in C957] to a physical row subspace. Choose (N-a) row pivot coordinates I for U. Exclude only the right columns with fewer than (eta D/2) neighbors in I. Their number (ble4(lambda/D)^2N/eta^2) follows from centered mixing (the expected edge count from I to those b columns is (geeta Db), versus actual (leeta Db/2)). Hence m=N−b right columns remain. Each retained neighborhood sees U with rank at least (eta D/2) by its distinct pivot row neighbors. In an exact decomposition of this tensor, choose all the generic auxiliary row inputs inside U, using (d+1leeta D/2) with (d=Theta_eta(D)) to guarantee neighborhood-wise independence simultaneously. Surjectivity W is onto the actual output image (C_{m act}subseteqmathbb F^G) of dimension (e_{m act}); its zero is literal zero in this original output array, not zero only modulo a later loss. B on retained columns is concise. The weighted skew proof gives (Rge e_{m act}+2m+(1-j/d)r_j-r_d/d). Under (Rle e_{m act}+3N) (larger already suffices), all prefix ranks (r_j) are (O(N)); use (j=lfloorsqrt dfloor) so three compression kernels lose (s_*=O_eta(N/sqrt D)) physical B columns as a subspace codimension. The common partition/scalar-block and inactive-term arguments from C957 apply verbatim, because all three lane tests use the same physical left U. Its global slot budget (sumsqrt{e_ell}le R-e_{m act}le3N) still gives (h=O(Nsqrt D)) lost output dimensions after small blocks and (O(N/sqrt D)) remaining large blocks.

For the α code rank on big coordinates, a kernel X inside U times the common physical right subspace of dimension (m-s_*) produces outputs inside h-space. The physical independent pivot sets project at least (Ddim X-D(b+s_*)) edge coordinates (degrees measured in original G). Thus α rank on the large union is (ge N-a-O_eta(N(D^{-1/2}+(lambda/D)^2))). For right kernel Y in a matching non-annihilating dual lane, pivot columns of Y and I supply independent edge coordinates. By mixing this count is at least
[
  eta D,dim Y-lambdasqrt{N,dim Y}.
]
It is (le h), so Young's inequality yields (dim Yle 2h/(eta D)+(lambda/D)^2N/eta^2). Right β rank is therefore (ge N-O_eta(N(D^{-1/2}+(lambda/D)^2))). Kneser on the complete original large blocks, compared with product upper (m+r_j), gives (r_jge N-a-O_eta(N(D^{-1/2}+(lambda/D)^2))). Weighted skew gives (Rge e_{m act}+3N-a-O_eta(N(D^{-1/2}+(lambda/D)^2))) for the retained-right restriction. Ordinary output rank lift recovers the (e_U-e_{m act}) lost output dimensions from any decomposition before deleting the bad columns. This proves the lemma; no input genericity from the full left space is assumed after restriction.

## 4. Contradiction for quadratic tape with s below 3N/2

On (A'=Uotimesmathbb F^2) every selected arm vanishes identically; among its restrictions to (A'oplus B), that arm is pure B. Replacing the other arm by only its A-part produces at most one bilinear gate per original slot. The deleted pure-B contributions sum to zero (the target vanishes at A=0), so this is a correct **ordinary bilinear** algorithm on the restricted A. Choose (E-e_U) original output factors independent modulo the restricted image and quotient them, keeping the restricted tensor and deleting those terms. Consequently its bilinear rank is at most (q-(E-e_U)=e_U+s).

Apply §3 with fixed (eta=delta). It forces (sge3N-a-o_delta(N)). With the bound (ale2(s-N)+o(N)) from §2, this would give (sge (5/3-o_delta(1))N), contradicting the hypothesis (sle(3/2-delta)N). Since arbitrary fixed (delta>0) was allowed, (sge(3/2-o(1))N). **The method does not prove a 5/3 lower**: the side-intersection U may cease to have positive density once s reaches 3N/2, so the lemma's hypothesis is then unavailable.

Prior framing: the standard upper is the width-two instance of Winograd's rearrangement [Bläser, *Fast Matrix Multiplication*, Example 4.8](https://theoryofcomputing.org/articles/gs005/gs005.pdf); [Shpilka's quadratic lower bounds](https://epubs.siam.org/doi/10.1137/S0097539702405954) address full square multiplication over finite fields, not this sparse width-two family. C958's mixed-lane bilinear lower does not in itself lower-bound arbitrary quadratic tapes, which is why the common-arm selection and restricted-input proof are necessary. Exact analytic candidate only; no publication.
