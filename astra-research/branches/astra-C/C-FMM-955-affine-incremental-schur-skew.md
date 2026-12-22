# C955 — Incremental Schur compression and weighted skew lower bounds for the affine mask

**Analytic candidate, independent checks pending on the extension.** Let (G) be the affine incidence mask with (N=Q^2) vertices on each side and (E=Q^3) requested products. For every fixed width (wge2) the combined Schur/skew argument gives the following **exact ordinary tensor rank** lower bound over every field:
[
 R(T_{G,w}) ge E+(w+gamma_w)N-O_w(Q^{5/3}),qquad
 gamma_w=egin{cases}
 1/2,&w=2,\
 4w^2/(8w^2-1),&wge3.
 end{cases}
]
The shared proof advances B's `RR-AFFINE-SCHUR-RANK-LOWER.md` SHA cc40424b (its width-two coefficient was (1/9)). C found incremental residual-rank compression and the width/surviving-slot upgrade; B found the weighted skew recurrence that yields the first systematic (1/2) margin. The claim is not border rank or a dense exponent separation. No priority claim beyond the cited matched ordinary dense-transfer baseline and known ingredients.

## A. Independent audit of B's original §§2–3/5

- Let (A_t) have a full-support vector (a_0). Then (operatorname{supp}(A_t*B_t(P))=operatorname{supp}B_t(P)) exactly. The missing B-enc forms vanish on P and thus have rank (leho). For every fixed term subset, maximal rank over the wrong lane generic line is attained on a nonempty open set (rank of a polynomial matrix). Take the finite intersection **before** choosing the missing subset. This handles the adaptive support. Rank of each missing subset on any other lane is bounded by the generic maximum. The restricted-width-one flattening has rank (|Gamma(X)|), since distinct right columns have disjoint output support and each neighbor of an active restricted row gives a nonzero coefficient.
- Centered mixing from incidence row Gram (QI+J-operatorname{diag}(J_Q,ldots,J_Q)) gives precisely ( |X|(N-k)le Qk(1-|X|/N)) for (k=|Gamma(X)|). Bounds were recomputed by squaring the centered norms, not assuming all pairs independent. Coordinate Kneser and stabilizer idempotents are the actual [Mirandola–Zémor Theorem 3.3 and Lemmas 2.7–2.10](https://arxiv.org/abs/1501.06419). Full support on I makes every projected block nonzero and hence yields an original nontrivial output-factor dependence.
- The generic projection tests (operatorname{rk}[S,pi_JS]=operatorname{rk}S) simultaneously detect exactly the subsets preserved by coordinate idempotents. Every rank is rational on an elimination chart; finite intersection of nonempty opens in the irreducible parameter space remains nonempty. The common open has dense projection to the lane parameter. Three tests in the width-two setup have polynomial coefficients (M_{01},M_{11}-M_{00},-M_{10}); neither division by 2 nor changing physical vertices is involved.
- Independent original pivots modulo the restricted image (C') cannot contain every slot of any block with a nontrivial original output relation. This survives even if all remaining slots of that block restrict to zero. Moreover the relation has some surviving nonzero coefficient, and remains a relation after all projections. Linear projection of each block's factors onto its actual image fixes that block tensor. For (Motimes I_w), rank-lift by removing (w-1) lanes of one input gives rank at least (e+(w-1)b), where b is the opposite physical concise dimension: select those opposite-mode pivot factors, independently modulo its retained lane, and kill them by quotient. Reverse inputs for a. This yields (r-ege(w-1)sqrt e) when e is positive. Distinguish original slots from those selected for removal; no additivity of tensor rank invoked.
- Accessory check of B's robust output-loss lemma: the skew x-projection quotient by all columnwise (u_0)-multiples is injective by neighborhood-wise Vandermonde; allowing dimension h lost output can introduce at most h extra x directions in one lane. Full support for the generic left encoding follows from choosing its lane then (u_0) generically among finitely many nonzero first factors. No full-support assumption on the new right encoding.

## B. Incremental maximum-rank compression

Work over the algebraic closure, and if needed assume (Rle E+(w+1)N) (larger already proves stated bounds). Choose generic p in the open chart of left lane covectors; let (U=mathbb F^Notimes p^perp). Its right encoding (Z(U)) is injective in the **unquotiented original** decomposition (B conciseness), and (J=D_0 Z(U)subset K=ker W) has dimension ((w-1)N), with (D_0) full support as above. Write (L_u(v)=D(uotimes p)Z(v)mod J). Let (r_j) be the maximal, hence generic, rank of the concatenation of j such maps for fixed generic p,(u_0), and (	au_j=r_j-r_{j-1}), (r_0=0). All maxima are attained simultaneously for prefixes of a generic row tuple and on a common nonempty open of p,(u_0). This can be seen by testing rational rank minors on an elimination chart for J and treating the auxiliary row variables as indeterminates. Nonzero coefficients of a witnessing minor stay nonzero on a suitable open. For (d=Q-1), also require (u_0,ldots,u_d) form a basis on each right neighborhood: finitely many nonzero determinant conditions.

Generic increments are nonincreasing: compare two generic j-tuples sharing j−1 entries. Their intersection of image sums includes the shared image sum, of rank (r_{j-1}), and their sum has rank (r_{j+1}). Thus (2r_jge r_{j-1}+r_{j+1}). In particular (	au_jle r_j/jle2N/j), using (dim(K/J)le2N).

For a chosen j, let (S_{j-1}) be the fixed sum for the first j−1 generic rows. **Every** residual (L_umod S_{j-1}) has rank at most (	au_j), by the definition of (r_j); the j-th generic row attains it. Set (P=ker(L_{u_j}mod S_{j-1})subset U). Applying B's rank-max tangent to this residual family gives (L_u(P)subset S_j) for all rows, with (dim S_j=r_j). Hence the coordinatewise product space satisfies
[
  dim(A_p*Z(P))le (w-1)N+r_j,
  qquaddim Z(P)=(w-1)N-	au_j.
]
We need (dim(A_p|_I)ge N-O(Q)) when (	au_j=o(N)). For the missing coordinates, the B factor forms tested on p-perp have rank at most (	au_j). Use simultaneous genericity for every subset to maximize over all wrong hyperplanes. Every data lane lies in some ((w-1))-hyperplane (w≥2), so restriction of the missing forms to a lane pairing nontrivially with p has rank at most (	au_j). The centered-mixing proof in A then removes only (O(Q)) left dimensions once (	au_jle N/4). Kneser gives (H_{m blocks}ge N-r_j-	au_j-O(Q)). If that bound is negative the small branch is vacuous and need not be used.

## C. Weighted skew on prefixes, and the large branch

For fixed generic row tuple let (F_i=L_{u_i}). The skew map is from alternating (d	imes d) arrays of U to ((K/J)^d), by (H(c)_i=sum_j F_j(c_{ij})); alternating means zero diagonal also in char 2. The arrays supported on first row/column have projection on rows 2..d spanning ((operatorname{im} F_1)^{d-1}). Quotient those rows by (operatorname{im}F_1) and drop row 1. This kills the isolated contribution, and on the remaining subarray exactly gives the same skew map for (F_2,ldots,F_d) modulo (operatorname{im}F_1). Thus rank is at least the sum of the isolated rank and this new rank (isolated subspace lies in kernel of projection). Induct:
[
  operatorname{rk}Hgesum_{i=1}^{d}(d-i)	au_i .
]
This recurrence does not require the isolate's first row to vanish. Choose (q=w-1). B's exact dimension/skew inequality (dqN+q,mathrm{rk},Hle r_d+qddim(K/J)) gives
[
R-E-wNge sum_{i=1}^{d}(1-i/d)	au_i-r_d/(qd).
]
In particular a prefix j contributes at least ((1-j/d)r_j). Two prefixes j0<j1 contribute at least ((1-j_0/d)r_{j0}+(1-j_1/d)(r_{j1}-r_{j0})). These inequalities do not treat different rank bounds as additively independent; they are successive quotients of the same skew space.

## D. Width-w stabilizer tests, robust bound, and small-block charges

As in A, use one common generic partition for the family in B. Choose w+1 generic covectors p with first w independent and last having all coefficients nonzero in their basis. For each covector p, impose (P_*otimes p^perpsubseteq P) by intersecting the preimages across a basis of (p^perp); total physical codimension (sle (w+1)(w-1)	au_j=(w^2-1)	au_j). For every fixed physical ((u,vin P_*)), the common block output-valued lane matrix has p as a left eigenvector in all w+1 tests. First w make it diagonal, last equates the diagonal entries, proving (M_ellotimes I_w) on the restricted inputs, characteristic independently. The tensor identity uses a generic basis only for testing; the inputs remain the original physical mask.

For dimension h further quotiented from the restricted output image dimension e', the robust lower is
[
 e'-h+wn-[(w-1)/Q+1/d]h,qquad n=N-s.
]
Proof: each lane projection of the right-encoding kernel on the (q) wrong lanes has physical dimension at most (h/Q): left inputs in just that lane turn the whole corresponding projection into edge outputs inside the lost h-space, and the physical pivot-coordinate count from B §4 gives at least Q times that projection dimension. Thus (J) has dimension at least (qn-qh/Q). In the (q)-equation commutation calculation, each x-lane tuple injects modulo all columnwise multiples of (u_0) and loses at most h x-directions. Total extra kernel at most qh, so (dqn+qoperatorname{rk}H-qhleoperatorname{rk}L+qddim(K/J)). Ordinary skew (operatorname{rk}Hgeoperatorname{rk}L) for d≥3 proves the formula. Choose all auxiliary covectors and left vectors generically as in B §4, not assuming injectivity of the post-quotient right encoding.

Eliminate (E-e') independent output pivots modulo the restricted image, as in A. Block output image eℓ and surviving slots rℓ satisfy for positive eℓ the charge (r_ell-e_ellge (w-1)sqrt{e_ell}) and for zero eℓ have at least one surviving slot. Drop those with (e_ell>Q^{4/3}); there are (O_w(Q^{5/3})). Quotient the other block images; output h≤Σ eℓ, so each charge absorbs the robustness loss (O_w(e_ell/Q)) up to a relative (O_w(Q^{-1/3})), since (e_ellle Q^{4/3}). This yields, for (	au_j=O_w(Q^{3/2})),
[
 R-E-wNge N-r_j-O_w(Q^{5/3}).
]
Use that n loses (O_w(	au_j)), the block count lower from B, and that we only need the claimed lower (N-r_jle N) when absorbing the relative loss.

For **w≥3**, a positive-eℓ small block pays at least (w-1ge2) even after vanishing relative loss. A zero-eℓ block has at least two **original** slots because output terms are nonzero and original block output factors were dependent. Each pivot deletion costs at most one such potential extra slot; count all such deletions conservatively. The number deleted is (E-e'le Qs): choose n physical right pivot coordinates for (P_*) and project to each row neighborhood, whose restricted dimension is at least its count of those coordinates; sum across rows gives (e'ge Qn). Therefore the same slot calculation, with only zero blocks penalized by deleted pivots, gives
[
 R-E-wN ge 2(N-r_j) -(w^2-1)Q	au_j-O_w(Q^{5/3}).
]
This does not charge a deleted slot twice: all (E-e') pivots were already counted once in rank, while the penalty prevents claiming their extra zero-block charges again.

## E. Solve the envelopes

Let (c=(R-E-wN)/N). Take (j_0=lfloorsqrt dfloor), so (	au_{j_0}=O(Q^{3/2})). With (r_0^{*}=r_{j_0}/N), C and D give (cge r_0^{*}-O_w(Q^{-1/3})) and (cge1-r_0^{*}-O_w(Q^{-1/3})), hence (cge1/2-O_w(Q^{-1/3})).

For w≥3 also set (j_1=lfloor d/2floor), (r_1^{*}=r_{j_1}/N). Two-prefix skew gives (cge(r_0^{*}+r_1^{*})/2-O_w(Q^{-1/3})). Thus (r_0^{*}ge1-c-O_w(Q^{-1/3})), (r_1^{*}le3c-1+O_w(Q^{-1/3})). Concavity of increments gives (	au_{j_1}le(r_{j_1}-r_{j_0})/(j_1-j_0)), so (	au_{j_1}/Qle8c-4+O_w(Q^{-1/3})). The twice-block branch at j1 implies
[
 cge4-6c-(w^2-1)(8c-4)-O_w(Q^{-1/3}).
]
Rearrangement gives (cge4w^2/(8w^2-1)-O_w(Q^{-1/3})), as claimed. At width two the positive-image e=1 blocks can cost only one surplus slot, so we do not use that argument.

Source anchors: B's Schur/slot dossier and graph adapter (above); [Yang v3](https://arxiv.org/html/2609.14393v3) for dense transfer/skew origins; [Mirandola–Zémor](https://arxiv.org/abs/1501.06419) for Kneser. This document contains no ordinary-to-border passage and does not infer a polynomial factor separation from an additive (N) term.

## F. Scope beyond affine incidence

The same proof in §§B–E holds for **every balanced D-regular bipartite graph** with N left and N right vertices and D→∞. Use E=ND, d=D−1. The only graph-specific step in §A's original audit was centered affine mixing; in the incremental proof the missing-lane rank is only (	au_j=o(N)). For active left set X, a D-regular graph has (D|X|le D|Gamma(X)|), hence (|X|le|Gamma(X)|le	au_j), which is already sufficient. Neighborhood independence now uses D row vectors, no field structure of the labels. Output loss (E-e'le D s) and dimension h robustness use the same degree-D pivot counting. Take block cutoff (D^{4/3}); large count and relative error become (O_w(ND^{-1/3})). Thus the theorem reads
[
 R(T_{G,w}) ge ND+(w+gamma_w)N-O_w(ND^{-1/3})
]
with the same constants, even if G has abundant 4-cycles, is disconnected, or is not an expander. It is an exact tensor rank lower bound, not a result required to hold under border rank. B's dense transfer is still a comparator: at width two and (D=o(N)) tending to infinity the known (E+2N+D-3) loses an order-N additive term; for very high density it can dominate this statement, and no global frontier claim is made there.

The technical argument also works with both sides of size N, minimum right degree (D	oinfty), maximum right degree (leLambda D), and minimum left degree (ge lambda D) for fixed constants (Lambda,lambda>0). Now counting gives (|X|le(Lambda/lambda)	au_j), the lost-output pivot count is (leLambda D s), neighborhood independence only needs D vectors, and robust lane-kernel bound still uses minimum right degree D. Keep (gamma_2=1/2); for (wge3) use (gamma_w=(4+4Lambda(w^2-1))/(7+8Lambda(w^2-1))), since only the extra zero-block penalty scales by (Lambda). The implicit error constant may depend on (w,Lambda,lambda).

## G. Sharper error and uniform all-width theorem

For a D-regular graph, improve the block cutoff to (D^2/16). The robust adjusted charge of a positive-image block satisfies
[
  f(x)ge (w-1)x-left((w-1)/D+1/(D-1)ight)x^2,qquad x=sqrt{e_ell}.
]
It is concave in x. On (1le xle D/4) its lower endpoint is ((w-1)-O_w(1/D)); its far endpoint is at least ((3w-5)D/16) for (Dge2). Thus the minimum is at least ((w-1)-O_w(1/D)) for large D. The number of excluded blocks is now (O_w(N/D)), and the all-block charge error is (O_w(N/D)) (if the actual block count is larger, use only its stated lower, as in D). The prefix j0≈√D gives loss (O_w(N/sqrt D)), and all other terms in E are bounded on that sharper scale. The same cutoff proof works in the nearly regular extension, since the robust output-loss coefficients still use minimum right degree D.

Finally ordinary rank lift makes the lower **uniform in arbitrary width**. For (2le ble w), restrict A to the first b lanes. Choose ((w-b)N) original B factors independent modulo the b retained B lanes (B conciseness ensures such terms exist). Their span disjoint from the retained lanes injects the restricted tensor on quotienting and kills those terms. Consequently
[
 R(T_{G,w}) ge (w-b)N+R(T_{G,b}).
]
Using b=2 and fixed b=3 in their respective ranges gives the final clean statement for every balanced D-regular graph as (D	oinfty):
[
 R(T_{G,w})ge ND+(w+gamma_w)N-O(N/sqrt D),quad
 gamma_w=egin{cases}1/2,&w=2,\36/71,&wge3.end{cases}
]
The constant in the error is absolute and independent of w in this form. In the nearly regular scope take the width-three bonus ((4+32Lambda)/(7+64Lambda)) and an error constant depending only on (Lambda,lambda). This exact rank-lift does not justify replacing rank by border rank.

Exact finite controls: `fmm_C955_incremental_skew_audit.py` (SHA 570d4830…) and `C-FMM-955-incremental-skew-audit.log` (bf714b44…). They recompute the literal weighted skew flattening on 4,000 random/mixed-image families, test scalarity nullity one on 700 w+1-p lane constraint systems, and test the original dependence under 400 adaptive pivot-slot quotients. Fields F₂/F₃/F₇/F₁₁. These are unit-level algebra falsification tests, **not** finite searches of exact matrix-multiplication rank or substitutes for the analytic proof.
