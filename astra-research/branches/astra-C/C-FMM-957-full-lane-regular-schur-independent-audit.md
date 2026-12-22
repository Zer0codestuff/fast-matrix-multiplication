# C957 — Independent audit of the full-lane regular Schur lower bound

**PASS analytic proof** of B's `RR-REGULAR-SCHUR-FULL-LANE-LOWER.md`, SHA 9337b6f50452080cbd77ce33d5a35c24a1ee4b5b4d1d920964d960ff643867c9, under its stated scope. For any balanced D-regular bipartite graph on N vertices each side and E=ND edges, any field, and all widths w≥2,
[
 R(T_{G,w})ge E+(w+1)N-O(N/sqrt D).
]
The O constant can be absolute and independent of w because only the width-two analytic argument is used. D is growing; no sharp finite-D inequality, rank-to-border transfer, general arithmetic circuit lower, or dense exponent improvement is claimed.

## 1. Compression and inactive indices

The generic chart is not obtained by requiring arbitrary many unrelated properties after choosing a bad specialization. ((t,u_0,u_1,ldots)) is irreducible; nonzero full-support (a_0), each rank-prefix minor, and neighborhood basis determinants may be imposed on one nonempty open. All maxima used by the residual rank tangent are over fixed generic (t,u_0): over this locus, every extra candidate (u) is bounded by the maximum of the j-concatenation. Concavity (2r_ige r_{i-1}+r_{i+1}) follows by submodularity on two overlapping generic i-tuples. Thus (	au_jle2N/j) and tangent compression costs only that codimension. The weighted skew recurrence was checked in C955; it continues to apply to every D-neighborhood, independent of graph expansion or label field.

For the projected coordinate stabilizer, impose constant rank of ([S,pi_JS]) for every coordinate subset, simultaneously on an open; this pins the entire partition and support I. At three distinct admissible t, each block restricted to common (V_*) satisfies zero contraction on ((p(t),q(t))=((1,t),(-t,1))). In fixed lanes the polynomial is (M_{01}+t(M_{11}-M_{00})-t^2M_{10}); zero at three distinct t forces scalar lane identity, including in char 2. Crucially, if an **original index is outside the common I**, (a_0) invertible in term coordinates implies its (eta_i) vanishes on (P_kotimes q(t_k)), separately in each snapshot k. Two different q-lines span the whole lane space, hence the factor really vanishes on (V_*otimesmathbb F^2), not just after some output cancellation. The zero terms need not be tracked after this step.

## 2. Slot budget and output rank lift

The (E-e') selected original output factors independent modulo the image (C') span a complement to (C') in the E-dimensional ambient output (W onto). Quotienting kills exactly the designated slots at minimum and keeps the original restricted graph tensor under the canonical injection of (C'). The full quotient can be **identified** with (C'); any mention of a block image protruding outside C' is harmless if referring to older ambient coordinates. Independently projecting the remaining output factors of each block onto its own actual image fixes each block tensor. The remaining partial tensors sum to the same full image, so (sum e_ellge e') even if images overlap or cancel on some individual inputs. No direct-sum rank assumption.

For a positive-image block (Motimes I_2), ordinary input rank lift gives (operatorname{rk}ge e+max(a,b)ge e+sqrt e) where (a,b) are the concise physical sizes. In either direction, use conciseness of the opposite two-lane input to select independent factors modulo the retained lane and quotient them after setting the other lane of the first input to zero. This argument counts actual surviving slots, even if they include zeros; no claim that a vanished block has a live gate is needed. It follows (sumsqrt{e_ell}le R-Ele3N). At cutoff (e_ell>D), large block number is (le3N/sqrt D); span of all small images costs at most (hle 3Nsqrt D) original restricted output dimensions. After killing those **modified output factors** one may use the untouched original input factors on the remaining large slots. This is not a robust rank bound on the quotient: it is only a factor encoding dimension test.

## 3. Large-block Kneser and the two physical pivot tests

Fix a designated common-partition snapshot with p and compression kernel P containing (V_*). If the A encoding on large slots kills a physical input subspace X in lane p, its output (against right (V_*) on any dual lane pairing to 1) lies in H, because all remaining quotient slots are annihilated. Pick physical pivot coordinates on X and (V_*), of sizes (dim X) and (N-s). On their pairwise rectangular product the input functionals are a pair of bases, so the **edge subset** gives independent tensor products of left/right functionals. Equivalently, unit pivot inputs realize unit values when projecting to those edge coordinates. At least (Ddim X-Ds) such edges survive, by degrees on both sides. Therefore (dim Xle s+h/D). The right test uses (Ysubseteq V_*) in lane (q(t)) killed by the B encoding on large slots; choose its matching (not p) left lane with all left rows free. Its (dim Y) pivot physical right columns give (Ddim Y) distinct independent projected edges, so (dim Yle h/D). The two lower bounds apply to ranks of the original restricted-factor codes even though terms surviving at those coordinates may have modified or zero output factors.

A union of full original stabilizer blocks is crucial. The projected Schur space is a direct sum of those same indecomposable restricted blocks; any new finer stabilizer idempotent on a retained block extends by zero to an idempotent of the original S and contradicts primitivity. Exactly one dimension per retained block. Thus coordinate Kneser is legitimate on that projected space, giving (dim S_{
m large}ge 2N-2s-2h/D-#mathrm{large}); original product upper (N+r_j) bounds it. Hence (r_jge N-O(N/sqrt D)). Plugging into B's verified weighted skew prefix with (j=lfloorsqrt D
floor) gives width-two (Rge E+3N-O(N/sqrt D)). The original width-w tensor is B-concise. Restrict its A to two lanes and quotient out a ((w-2)N)-term basis modulo the retained B lanes: these slots die and the width-two slice embeds. Combining yields uniform all w. The argument works after algebraic closure, a permissible direction for lower bounds over the data field.

## 4. Prior comparator and its limitation

The direct dense restriction is (langle D,2,N
angle): a D-dimensional Vandermonde row subspace restricts invertibly on each D-neighborhood, with disjoint edge-output columns, so each local output chart contributes the full dense column. [Yang v3 Theorem 2](https://arxiv.org/html/2609.14393v3) gives (DN+2N+D-3) for (Nge Dge4), already all fields. Width rank lift gives (E+wN+D-3). [Bläser's 1999 rectangular theorem](https://doi.org/10.1007/S000370050028), ordered (langle k,ell,m
angle) with (2le kle m), gives (kell+ell m+k-ell+m-3); on the dense width-two comparator its best ordering for D growing gives (DN+N+D-1), weaker. Landsberg's familiar [large rectangular rank theorem](https://arxiv.org/pdf/1206.1530) as stated treats (langle n,n,m
angle), not the unequal dimensions (D,2,N). These sources do not imply the new sparse additive N via that restriction. Indeed any **single** dense (langle a,2,b
angle) embedded with (a,ble N) and (able E), even granting the output-lift credit (E-ab), can only yield (E+2b+a-3le E+2N+D-3) from Yang (order (ale b)). The last inequality follows by maximizing a at (min(b,E/b)), monotone in b on both regimes. This rules out that specific prior transfer, not every possible older method.

For (D=o(N)) tending to infinity the audited gain beyond Yang's matched baseline is (N-D-O(N/sqrt D)=(1-o(1))N); for (Dapprox N) or specially stronger fields/dense shapes no superiority claim. This is not a novelty certification across all literature.

## 5. Separate irregular/imbalance consequence

The same proof in §§1–3 gives a quantitative nonsquare extension, without assuming expansion or biregularity. Let the physical side counts be n left, m right; left minimum degree (d_L), right minimum (d_R), right maximum (Delta_R), all nonisolated. Set (d=d_R-1), choose (1le jle d), and set (M=n+m). Use d+1 generic row vectors independent after restricting to each right neighborhood: Vandermonde works as each has at least (d_R) rows. In the width-two proof suppose (Rle E+2m+n), else trivial. Then (r_dle M), (	au_jle M/j), and (sle3M/j). Small cutoff (e_ellle L^2) now gives (hle(2m+n)L) and large count (le(2m+n)/L).

For α-pivot test keep (d_Ldim X-Delta_R s) projected edges; for β-pivot test keep (d_Rdim Y). Thus Kneser yields
[
 r_jge n-(1+Delta_R/d_L)s
              -h(1/d_L+1/d_R)-#mathrm{big}.
]
The skew prefix has baseline E+2m; after width lifting, choosing (L=(1/d_L+1/d_R)^{-1/2}) and (j) near (sqrt{d(1+Delta_R/d_L)}), gives
[
 R(T_{G,w})ge E+wm+n
   -O!left((m+n)left[
          sqrt{(1+Delta_R/d_L)/d_R}
          +sqrt{1/d_L+1/d_R}
ight]
ight).
]
When a scale cannot be chosen or a projected rank bound is nonpositive, the displayed error already has order n+m and the width lift of the width-two output flattening E supplies the inequality with a larger absolute constant. This extension uses no uniformity of physical degrees except the displayed minima and maximum. One may transpose and take the better orientation. For biregular graphs oriented with m≥n, (Delta_R/d_L=n/mle1); the error simplifies to (O((n+m)/sqrt{min(d_L,d_R)})). This yields a positive n-scale correction when n dominates that error, not for arbitrary imbalances. No independent publication or user notification.

## 6. Finite falsification controls

`fmm_C957_full_lane_projection_audit.py` independently tests the induced physical-pivot edge product rankings (regular and irregular masks) and exact projected stabilizer partition across complete-block unions. Results: 640 induced-pivot product bounds (half regular, half irregular), 144 exact projected partition checks over F₂/F₃/F₇/F₁₁; all passed. Replay SHA c613d81e…; log SHA 9f51fd7d…. These are not a finite proof of the global rank statement; the global deductions are the linear algebra above.
