# Stronger theorem: deterministic logarithmic word precision, backward and forward cluster accuracy

This strengthens the local-reference precision analysis for the algorithm in [PROOF.md](PROOF.md). It keeps both the empty-buffer shift method and the complementary-coordinate projector recursion. The new point is a local reference reset, which avoids multiplying a scale-dependent perturbation bound through the entire tree. A second local block-backward analysis gives logarithmic precision even for the full eigensolver.

**Precision theorem.** For the main normalized Hermitian eigensolver, all fixed-grid mantissas and positions can be chosen with O(log(n/eps)) bits. The actual bit-work remains n^(omega_Z+o(1)) polylog(n/eps) plus compact input/output encoding cost. There is no gap or condition parameter for ordinary normwise backward error. This gives the same order of precision as the randomized Hermitian result of Shah (SODA 2025), now deterministically, though no optimal leading constant or performance claim is made. The same logarithmic order suffices for deflation of approximate orthogonal projectors, with target forward error eta plus the input perturbation, and for oblique projectors with the additional term log(K+1).

It also gives genuine forward-accurate cluster frames for the exact normalized input, with cluster diameter O(s), by using a polynomially smaller local arithmetic tolerance than the gap guaranteed by the empty-buffer search, **without** an extra log n factor in word length. Arbitrary individual eigenvectors inside unresolved near-degenerate clusters are not claimed. For the normwise result alone, the local backward ledger below suffices.

## A. Reset the reference at every coordinate recursion node

Input H=H* is a stored Hermitian matrix promised to be within 1/16 of an exact orthogonal projector. Define the node's exact reference P=1_{H>1/2}, not the parent's true ideal subprojector. The threshold 1/2 has a fixed gap. Compute a very accurate approximate projector Pbar of P by the bounded sign iteration, with ||Pbar-P||<=zeta for the chosen local error zeta. Use the actual Pbar principal blocks Abar,Bbar to select a threshold t in [3/8,5/8], as in the main proof. The threshold is separated from spec(Abar) and spec(I-Bbar) by g>=c/(d+1)^2, and the same counts and gap >=g/2 hold for the principal blocks A,B of exact P provided zeta<g/2.

Let E0=1_{A>t}, F0=1_{B>1-t} be the exact child projectors of the exact P. Let E1=1_{Abar>t}, F1=1_{Bbar>1-t} be the corresponding exact projectors of the *stored* principal blocks. Then

    ||E1-E0|| + ||F1-F0|| <= C zeta/g.

Compute approximate Ebar,Fbar from Abar,Bbar to operator error zeta by sign, preserving Hermiticity. They are valid inputs for the next node. At that node, the exact reference is instead E2=1_{Ebar>1/2} (or F2=1_{Fbar>1/2}), and the fixed half threshold implies

    ||E2-E1|| <= C zeta,  ||F2-F1|| <= C zeta;
    rank(E2)=rank(E1)=rank(E0), rank(F2)=rank(F1)=rank(F0).   (A1)

The recursion hypothesis gives actual child frames within e_{d'} of some exact orthonormal frames of E2,F2. Align those exact frames to E0,F0 by projection and bounded polar normalization (main proof §2 robust wrapper). This costs at most C zeta/g in operator norm in addition to e_{d'}, not a multiplicative amplification of the existing e_{d'}. At the parent, the exact complementary-block identity now applies to these aligned ideal frames. Form actual W=Pbar diag(Xbar,Ybar) by rounded products, normalize by the bounded Gram inverse square root. Section 2's Lipschitz bound gives

    e_d <= C (max(e_floor(d/2), e_ceil(d/2)) + (d+1)^2 zeta).  (A2)

Base d=1 has exact scalar rank and exact frame. Empty/full true rank can also be detected by rounding tr(Pbar) if d zeta<1/2; return empty or identity. No recursion is ever called with an ambiguous or non-projector-like input.

The essential distinction from the conservative original proof is that the **local error** (d+1)^2 zeta is added anew, whereas the child frame error is multiplied by only a universal constant. C is independent of d, zeta and the threshold. Unrolling (A2) for the at most ceil(log2(n+1)) coordinate levels gives e_d<=zeta (n+1)^C0 for a universal C0, absorbing the geometric depth and d^2. Choose zeta=eta/(n+1)^C1 with a sufficiently large fixed C1 and fixed safety constant. Then the final frame is eta-close to an exact orthonormal frame of the original node's precise reference P. If the original input approximated a different true projector P0, the fixed-gap perturbation/aligning argument gives additionally C||H-P0||, as before. This is the intended robust guarantee for arbitrary stored approximate projectors.

All selected gap values and count accuracies are inverse polynomial in n. Each sign call needs q=O(log n+log log(1/zeta)) bounded polynomial iterations. The rounded cubic estimate in the main proof gives sufficient fixed-grid bits O(log(n/zeta))=O(log(n/eta)). The bounded inverse-square-root binomial polynomial has O(log(1/zeta)) terms, O(log(1/zeta))-bit coefficient denominators, and rounded error can be paid by O(log(n/zeta)) bits using the convergent geometric moment bound. Each elementary product (including the normalization construction) is rounded finely enough to cost <=zeta in aggregate at that local node. If using a fixed grid throughout, allocate an extra O(log n+log log(1/zeta)) guard; this is still the asserted logarithmic order. Resetting at every child adds exactly one bounded sign invocation per recursion node. Thus the same dimension-halving MM aggregate bound holds.

For oblique projector deflation the initial product and normalization in main §2 use a gap polynomial in 1/(K+1); the same estimate adds O(log(K+1)) bits to the original range-projector construction. Subsequent resets use only orthogonal projector inputs.

## B. Local backward error for the spectral recursion

Normalize the original input as in main §3 and round it to a fixed grid; choose normalized target 0<e<=eps/(16n), with e dyadic within a factor two of this bound. Work at every spectral node with the **actual stored Hermitian H** as its exact reference, not with a recursively propagated ideal restriction of the original input. Use a dyadic central width s and a local frame/product error eta, both at most e/(C D), where D=ceil(log2(n+1))+2 and C is a sufficiently large universal constant. For the basic backward statement they can both be this order. The stronger cluster statement in §C chooses eta smaller polynomially.

The median and safe shifts now apply directly to H, with gap g>=c s/(d+1)^2. The exact three spectral projectors P_L,P_C,P_R of H are separated by those gaps, and sign yields approximate projectors internally to any desired zeta. By §A, each approximate projector supplies a frame eta-close to an exact orthonormal frame of the corresponding H-subspace: the wrapper's reference projector differs by O(zeta); choose zeta appropriately smaller than eta. This is a local statement about H, independent of all previous errors. Let U denote the exact concatenated three frames of H and Ubar their actual concatenation, with ||Ubar-U||<=C eta. Then

    ||Ubar*Ubar-I|| <= C eta,   ||Ubar|| <= 1+C eta.

The exact U* H U is block diagonal. Form each stored child H_L,H_R by rounded actual frame compression, and also a stored center block H_C if retaining forward clusters (see §C). Each stored block differs from the corresponding exact compression by at most C eta ||H|| + eta. The exact center spectrum is contained in an interval of width s around mu; thus for ordinary backward diagonalization replace it by mu I. Writing Dbar=diag(H_L,mu I,H_R),

    ||H-Ubar Dbar Ubar*|| <= C(s+eta),                       (B1)

as long as ||H||<=2. The base scalar is exact at its stored grid. Along any active branch,

    ||H_child|| <= (1+C eta)^2 ||H||+eta.

With eta D sufficiently small and ||H_root||<=1 plus rounding, the bound ||H||<=2 is preserved (adjust constants or normalize initially to <=1/2). The median-search starting interval [-2,2] and all sign-shift bounds from the main proof remain valid. Counts of the actual H outside dimensions are at most floor(d/2); no approximate inertia assumption or transfer of ranks to an old conceptual matrix is needed. The center is terminal and nonempty. The depth remains at most D.

Let rho_v denote the actual operator backward error of the recursively assembled eigendecomposition of H_v, and a_v its orthogonality defect. At a node form

    Qbar_v = round(Ubar diag(Qbar_L,I,Qbar_R)),

with all actual matrix product errors bounded by eta. Exact concatenation would give

    a_v <= (1+C eta) max(a_L,a_R) + C eta;
    rho_v <= (1+C eta)^2 max(rho_L,rho_R) + C(s+eta).       (B2)

The same inequalities with adjusted universal constants account for the final product rounding: all frame norms remain <=2 by the first inequality and induction, and all assigned diagonal entries are bounded by 3. Empty child groups cost zero. At each depth, one takes a maximum over mutually block-diagonal errors, not a factor of the number of blocks. The bounds follow directly from the norm of block-diagonal matrices and (B1). Since eta D is small, (B2) gives a_root<=C' D eta and rho_root<=C' D(s+eta). Choose s,eta as above with constants sufficiently small. Input rounding paid within e, this gives the desired normalized backward and orthogonality errors, and rescaling yields the main theorem. Sorted approximate eigenvalues agree within the normwise tolerance by replacing Qbar with its nearest exact polar unitary (orthogonality defect controls this replacement) and applying Weyl. No genuine subspace of the original input was needed for this backward argument.

Local tolerances satisfy log(1/eta)=O(log(n/e)); even the principal-block reset sign budget of §A stays O(log(n/e)). Therefore all fixed-grid mantissas and positions in the actual algorithm have O(log(n/eps)) bits, not just a polynomial-log upper bound. The bit lengths of input exponent fields are separate; global compact scaling uses them without expansion. Word-level constants are not optimized.

## C. Forward cluster labels with the same logarithmic precision

For the additional forward guarantee, choose arbitrary desired internal cluster width s (say e/(C D)) and forward error 0<theta<1/4. Use eta sufficiently smaller, of order

    eta <= c theta s / [(n+1)^2 D^2],                       (C1)

and if necessary smaller than the backward-accuracy choice in §B. For forward cluster accuracy set the initial normalized input rounding error in operator norm to at most eta, as in LINEAR-NOTE.md. This still has logarithmic word length O(log(n/e)+log(1/theta)); for theta=e it is O(log(n/eps)). Keep each actual compressed center block H_C in the reasoning (it can be discarded after use, or returned as part of the block factorization). Unlike (B1), the local block factorization with all three stored compressed blocks then satisfies

    ||H-Ubar diag(H_L,H_C,H_R) Ubar*|| <= C eta;             (C2)

no s term. The eigenvalues of each stored child block are, ordinal by ordinal, within C eta of the eigenvalues of the exact selected H spectral subgroup, by Weyl applied to the exact reference compression. Each split boundary used in the tree was separated from its H spectrum by at least g_* = c s/(n+1)^2. Thus for every descendant terminal block, all its eigenvalues remain in the ancestor's chosen open side or center interval with a margin >=g_*-C D eta from each applicable ancestor boundary. To verify this induction, at the first split the exact spectrum of the selected subgroup has the margin g_*; the corresponding stored compressed block has margin g_*-C eta. Every later descendant selects a subset of its immediate parent's eigenvalues and perturbs that subset by <=C eta again. This consumes at most D such errors, irrespective of how boundaries deeper in the tree were chosen.

The different terminal groups have a total order (left subtree, center, right subtree). Two distinct terminal groups first separate at some common-ancestor boundary; the induction proves all eigenvalues of the earlier group lie below that boundary minus g_*/2 and all eigenvalues of the later group above it plus g_*/2. In particular any adjacent terminal groups have actual stored block spectral separation >=g_*. The exact selected center of its own node has diameter <=s, and its stored block H_C differs by <=C eta, so all terminal blocks have diameter <=s+2C eta. Scalar terminal blocks pose no issue.

Assemble Qbar and block diagonal C_tot of *actual stored terminal blocks* rather than their assigned scalar diagonals. The recursion (B2) with s replaced by zero, using (C2), shows ||H_root-Qbar C_tot Qbar*||<=C' D eta and orthogonality defect <=C' D eta. Let Q0 be the exact nearest polar unitary of Qbar. Norms of all blocks are <=2; hence the Hermitian matrix H0=Q0 C_tot Q0* differs from the original normalized exact input by at most C'' D eta (including initial rounding). The terminal column groups of Q0 are exact spectral subspaces of H0. For each boundary an ordered true spectrum gap of H0 is at least g_*, and the original Hermitian input has the identical number of eigenvalues on each respective side by Weyl and the error bound. The half-line projector perturbation inequality in main §2 bounds the two interval projector differences by O(D eta/g_*) <=theta after choosing the constant in (C1) small. Thus every terminal column group of the computed Qbar is an approximate frame of the corresponding exact invariant subspace of the original Hermitian input; alignment costs O(theta)+O(D eta). The true eigenvalues of that group lie within s+O(D eta) width by Weyl. This establishes forward cluster projectors simultaneously, even though no individual vector inside an unresolved near-degenerate group was selected. If a desired original relative/absolute gap is larger than s+O(D eta), a cluster cannot straddle it; choose s accordingly. For very tiny unstructured eigenvalues the scale is still normwise, not high relative accuracy.

The dense Hermitian perturbation and balanced SVD consequences of main §4 therefore inherit logarithmic word precision via this improved diagonalization/deflation (normal matrices can use the forward H cluster property with theta smaller than the desired normwise error of K). This remains strictly a structured normal/Hermitian result, not a solution of general nonnormal diagonalization or an exact diagonal Minami perturbation. For the SVD dilation select the initial safe positive cut with gap g>=c s/(m+n+1)^2, use the robust deflation promise to approximate its positive range independently, and compress before applying the logarithmic-precision eigensolver. The projector and frame perturbations require only inverse-poly(n,1/e) local tolerances; actual total dimension m+n. 
