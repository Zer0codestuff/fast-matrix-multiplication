# Net shortening after plus moves, with a gap

Fix a finite field, a peak allowance s≥0, and a saving gap g≥1. The input is **one** correct ordinary square matrix multiplication scheme of length L. Distinguishing the following cases is PSPACE-complete:

- Yes: a sequence of exact flips, merges and plus moves of length in products never above L+s reaches L−g terms.
- No: no sequence within that peak reaches even L−1 terms.

The result holds even if the no case is enlarged to allow all exact replacements with at most w old and w new terms, for any fixed w≥2. The published plus model fits w=3. The positive path only needs two-to-two shears and two-to-one merges, even for g>1. The proof is for ordinary square schemes even within a subpolynomial factor of their optimal exact tensor rank. Taking the full physical symmetry quotient does not weaken the no case. No matrix multiplication rank bound is claimed.

The target is a **net** saving relative to the original scheme. A return to that original count after an earlier plus move is not success. This is the stopping condition used in the published [meta flip search](https://arxiv.org/abs/2510.19787), §2. [Arai–Ichikawa–Hukushima](https://arxiv.org/abs/2312.16960), §4 introduce plus transitions to leave fixed-level components; unbounded connectivity does not give a path below the prescribed peak. The earlier fixed-level first-reduction theorem and the earlier bounded-peak *specified endpoint* theorem do not decide the one-input net-saving question.

## 1. Add observers without adding latent dimensions or masks

Use configuration-to-configuration AND/OR nondeterministic constraint logic ([Hearn–Demaine](https://erikdemaine.org/papers/NCL_TCS/paper.pdf), Corollary 6 and Theorem 12). The source and target are distinct known legal configurations. Equality is a trivial yes case and can be mapped to a fixed yes instance using two distinct legal neighbors. Start with the replicated matrix-completion core from [the bounded-peak proof](../bounded-peak-flip-graph/BOUNDED-PEAK.md). Its specified identity block has side R; each of its τ free coordinates gives an independent unit-mask slice. Put r=R+τ. Every exact formula needs r terms by identity compression in the prescribed-coordinate quotient.

For each edge partition its orientation replicas into g groups of the same size m₀. Add one fully specified row p_b of the tail first-factor space per group, b=1,…,g. In X put a 1 at each *first* endpoint incidence whose replica belongs to group b, and zero at every other latent incidence. This definition is independent of the designated target. In Z, put the desired outward bit of the designated target at the observed d-column for each such replica, and zero at the d-columns of all other groups. In test columns put the constants equal to XY for the specified X row and fixed test entries of Y. All entries just described are fixed, not masks. They leave the previous witness rows, masks, and all ordinary edge-verification rows unchanged. In particular every p_b error row restricted to d-columns is supported only on that group's d-columns.

There is an exact rank-R completion at the specified target: fill its actual replicated orientation, pick legal canonical Boolean witnesses, and then set Z=XY. Therefore the resulting *one fixed core tensor* has rank exactly r, regardless of whether the target configuration is reachable from the input source.

For any legal source configuration keep the usual R active dyads from [I;X] and [I,Y], choose canonical masks to account for the free coordinates, and include the g compensation slots

    e_(p_b) ⊗ D_b ⊗ e_0,      D_b = (targets − observed bits in group b)

suppressing zeros. Every coefficient of the enlarged masked tensor is correct. At the source all g slots are nonzero because the source differs from the target and every group observes replicas of every edge. At the target all g slots vanish. This is an explicit input formula with r+g terms; the reference decomposition of length r is available from the designated legal target, but it is not part of the output of the reduction.

## 2. The observer update is local

Canonical witness updates use the earlier two-term mask-collector shears. New p-row components in the active A factors do not change the B differences or the masks, and cannot make a factor zero because the relevant active anchor banks stay independent. Thus no extra operation is needed for a witness switch.

A source edge reversal is taken one replica at a time. Choose all affected witnesses to avoid that replica, as in the preceding replicated proof. In the active pair let k be the first endpoint and l the second. The usual active and orientation-mask shears expose their A differences. In the active slot this difference is now a+p, where a=e_k−e_l and p=e_(p_b); in the matching mask slot it is still a. The other active factor is B, the mask uses d=d_(e,j), and their third factors are e_0 and c. The correction slot, if nonzero, is p⊗D⊗e_0. A flip of the source bit changes its outward value by δ∈{−1,+1}. The required change on these three slots is

    (a+p) ⊗ B ⊗ e_0   →  (a+p) ⊗ (B+δd) ⊗ e_0
     a    ⊗ d ⊗ c     →   a    ⊗ d ⊗ (c−δe_0)
     p    ⊗ D ⊗ e_0   →   p    ⊗ (D−δd) ⊗ e_0.

It is exact. First shear the active and observer slots sharing e_0: subtract p from its first factor and add B into D. Then shear the active and mask slots sharing a to transfer δd with the opposite mask-decoder update. Undo the first shear using B+δd, not the old B. The observer is now D−δd. The temporary D+B is nonzero since B contains its own latent coordinate and D only contains d-columns. If D−δd=0, the last shear is the ordinary merge of two slots sharing both B+δd and e_0. Finally undo the original active and mask exposures.

If D=0 initially, the correction slot is absent. Apply one standard plus to the active and mask slots, with the second/third roles exchanged and the second slot rescaled as needed. It is exactly the split-and-flip

    p⊗B⊗e_0   +   a⊗(B+δd)⊗e_0   +   a⊗d⊗(c−δe_0).

Then use the final two-slot shear between the first two terms to restore a+p in the active first factor and leave observer −δd. This is precisely the two-to-three plus identity of [Moosbauer–Poole, Definition 3](https://arxiv.org/abs/2502.04514), with ordinary permutations of the three modes. Each nonzero slot in the positive sequence stays an actual product: the mask decoder has a nonzero mask coordinate, and all active B factors retain latent pivot coordinates. Any birth occurs only when that group's correction was absent, so no step exceeds the original r+g. For the positive direction take a legal source route stopping at its first visit to the target. During one original edge reversal all other original edges stay uniform. If some other edge differs from the target, every observer still has a nonzero discrepancy there. If no other edge differs, then that original reversal ends at the target and is the final one. Hence any disappearing observer needs no subsequent birth. The displayed plus step demonstrates reactivation if one continues after a saving, but is not needed for a positive route. The route reaches r terms using only two-to-two shears and two-to-one merges.

## 3. Any net saving certifies that the target has been reached in the source graph

Use the already proved rank-defective completion readback. At any visited ordinary state, the active core projects to an exact list of length at most r+its cluster excess. The common-ballast cluster transfer allows the same comparisons through temporarily pooled clusters and changing first pivots. Relative to its rank-r core, total excess is at most g+s, so the broad bridge deficit bound is S=g+s+w, and the rank bound on the differences between consecutive Y readbacks is K=9(g+s)+14w+5. Choose m₀ sufficiently large that

    m₀ ≥ 2S+1  and  g m₀ > K+4S.

Then rank-defective readbacks have overlapping legal configuration cubes at every comparison, as in the fixed-endpoint theorem; the added observer rows cannot invalidate any old diagonal defect submatrix. At the input formula every readback yields the intended source. Indeed in the prescribed-coordinate quotient the R active dyads have separate private identity entries, and the g compensation dyads are supported on their disjoint observer rows and d-columns (and are nonzero), so their projections are independent of one another and of the R active ones. Mask dyads have zero projections. Thus there is just their basis; the lifted base slice is the unique sum of the canonical active and observer dyads. Its X,Y sleeves are the canonical source despite the g tail errors.

Now suppose the ordinary list becomes strictly shorter than its initial length. The cluster invariant prevents a total count below the core rank plus its ballast count, and all cluster excesses are nonnegative. Its active core therefore has excess at most g−1. Choose any readback at this state. The tail error rank is at most g−1. On the observer rows against their d-columns, different rows have disjoint column supports, so at least one observer row has no error. For every original edge, this row fixes all m₀ first-incidence values of its group to the target outward bit. At most g−1 outward-sum rows can be wrong; all other replicas of this group have the prescribed opposite endpoint too. Hence at least S+1 valid replicas per edge vote for the target because m₀≥2S+1. For nonbinary fields these particular valid replicas are forced, not neutral. The target belongs to this state's legal readback cube. The earlier overlapping-cube walk from the initial readback reaches it. Therefore a negative source instance cannot reach even one term fewer. This proves the gap without specifying any endpoint scheme in the output instance.

Membership follows as before from the finite field, explicit tape and finite cap: count all states polynomially in the exponent, then guess a simple path with a polynomial-space counter and exact local tests. The corresponding promise gap problem has the same PSPACE-hardness through this explicit reduction.

## 4. Fast ordinary embedding and physical quotient

Apply [the fast bounded-peak compiler](../fast-peak-flip-graph/FAST-BOUNDED-PEAK.md) and its full-first-output retractions to this same core. Its ballast depends on the masked tensor K, not on a choice of completion. Use the reference r-term core formula at the supplied legal target in the cluster rank analysis. Initial core cluster excess g suits the excess-only scalar pinning lemma, now with total excess ≤g+s and protection cap w+30(g+s). With g,s,w fixed the protected spans, feature-code construction and correction sizes are the same as in the fast endpoint result. The ordinary source scheme has the fast background count plus g core excess terms and subleading overhead. The slow optimal-seed search gives n^(omega+o(1)) products. Over characteristic two the known AT47 seed gives 47^h+O(n² log n) products at n=4^h. Unlike specified endpoint connectivity, the orbit quotient does not need any symmetry guards here: lift any quotient route starting in the given coordinates, and a strict product saving remains a strict saving after every physical symmetry. The no-case argument applies to whatever exact shorter formula the lifted route produces.

The proof does not use a fresh rank bound on ordinary multiplication. It also does not assume that the constructed starting scheme is optimal, that near-optimal schemes are typically hard, or that longer unrestricted paths cannot shorten a negative instance.


## 5. Unary budgets and a coefficient-domain variant

Without the fast-count restriction the same gap holds uniformly for unary g,s,w. Use the original bounded-peak theorem's polynomial finite-field ballast on the entire ordinary residual, not the new fast compiler's fixed-cap feature search. The number gm₀ of replicas, all witness and cross-test counts, extension-field stencil width and protected cap are polynomial in these input parameters. This gives no uniform fast-count statement for growing parameters.
