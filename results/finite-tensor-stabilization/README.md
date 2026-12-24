# Finite tensor stabilization and the exact large-amplification spectrum

What happens to asymptotic tensor rank when a fixed tensor is multiplied by an independently placed large matrix? The known general stabilization theorem gives convergence to the largest cut flattening rank after dividing by the matrix rank. For graph tensors, recent work even determines eventual equality or a positive correction near dominant edges. Here we give a **complete finite stabilization decision and sharp correction for arbitrary direct sums of arbitrary shared-label hypergraph tensors**, an exact eventual formula for arbitrary direct sums of graph tensors, and a reduction for arbitrary coefficient tensors. All geometric rank theorems below are conditional on precisely identified recent spectral geometry results.

Let a fixed nonzero tensor T be the direct sum of weighted hypergraph tensors T_i on the same k≥2 sites over any field. Write r_i(S) for the integer cut rank of summand i. Let M = max over nontrivial cuts S of sum_i r_i(S), the largest cut flattening rank of T. A critical partition (P,F,C) has nonempty disjoint shores P,C with identical component rank vectors attaining M, and a possibly empty intervening set F. In summand i, let h_i be the total base-2 logarithmic width of labels meeting P,F but not C. The reverse one-sided width is equal. Define

    H_* = max over critical partitions of sum_i (r_i(P)/M) h_i.

For an external identity matrix E_q of size q on two new sites, the theorem gives the following expansion as integer q tends to infinity:

    log_2 Rtilde(T external E_q)
       = log_2(q M) + H_*^2/(4 log_2 q) + O_T((log q)^(-2)).

If H_*=0, rank equals qM exactly for every sufficiently large integer q. If H_*>0, it strictly exceeds qM for **every** finite q. The decision is a finite integer cut-profile test, not a numerical rank approximation or a claim of polynomial-time enumeration in the number of sites. Nested maximizing cuts alone are not the correct test for general hypergraphs, because a shared label spanning both shores can include the intervening sites at no leading-order penalty.

## Proofs and extensions

- [HYPERGRAPH.md](HYPERGRAPH.md): the complete decision and sharp first correction for all weighted hypergraph sums. The proof localizes the potential excess to critical cores, using an endpoint-sensitive geometric estimate, strict convexity of the positive spectral sum, and exact cut-rank tensor trains. Section 5 extends the finite-stabilization equivalence to arbitrary coefficient sums by testing only finitely many compressed critical cores; this is a localization theorem, not a general decision algorithm for arbitrary tensors.
- [GRAPH.md](GRAPH.md): for arbitrary finite direct sums of ordinary graph tensors, the entire eventual rank is an explicit maximum of finitely many one-variable functions. Obstructions are exactly repeated maximizing component profiles on a strict nested chain of active vertices. Additional Schanuel input gives the eventual arithmetic dichotomy: heterogeneous winning profiles always give transcendental ranks for all sufficiently large integer amplifications; homogeneous nonstabilizers have algebraic exceptions only on an explicit integer geometric sequence. The arithmetic claim is conditional on Schanuel separately.
- [GROUPED-GRAPH.md](GROUPED-GRAPH.md): exact eventual formula and arithmetic for grouped or external bipartite graph amplification.
- [GROUPED-HYPERGRAPH.md](GROUPED-HYPERGRAPH.md): complete finite decision under grouped heavy hypergraph amplification splitting every heavy label and containing at least one pair edge. Sharp leading coefficient for pair-edge heavy graphs, honest two-sided bounds for general anchored hypergraphs. It strengthens the critical-core test to a matrix on the two marked boundary banks, rather than extra legs.
- [EXTERNAL.md](EXTERNAL.md): for any old tensor and any disjoint shared-label hypergraph resource of product width Q and maximum label arity r, external amplification is no more expensive in asymptotic rank than one r-party common label of width Q; equality for rainbow-colorable uniform resources. In particular every disjoint bipartite graph tensor is equivalent to one external identity matrix of product edge width, for every integer width, not just eventually.

## Prior results and assumptions

Liu ([Theorem 5.1](https://hexagonmath.org/pdf/2611.00972v1)) gives the known general limiting stabilization; Tomar ([Proposition 7.11 and Remark 7.12, v8](https://hexagonmath.org/pdf/2612.00226v8)) gives the general sharp order of its logarithmic error. Wang–Cao–Li–Gao ([Theorem 34 and Corollary 35](https://arxiv.org/html/2611.37796v1)), Winters ([Dec 17](https://hexagonmath.org/2612.03636v1)) and Grenfell ([Theorem 1.1 and Corollary 4.2, v2](https://hexagonmath.org/pdf/2612.03430v2)) already handle dominant edges or heavy bipartite weights on a **single graph**. We use Grenfell's exactness and rigidity to solve the nonlinear spectral sum across different graph components; we do not claim new single-graph dominant-edge exactness. Zhou's [spectral geometry](https://arxiv.org/html/2611.38525v3) gives earlier shared-label and graph-shadow results.

The new general hypergraph and critical-core arguments rely on the named November 24 compatible spectral geometry and exact rectangular rank results, and Yan–Gan's [December 22 three-site variance theorem](https://hexagonmath.org/pdf/2612.05934v1), Theorem 2.2. The exact graph law additionally uses Grenfell v2. These are recent preprint inputs; we do not reprove them here. The arithmetic sections alone also use [the December 11 Schanuel theorem](https://github.com/openai/math/tree/main/preprints/Schanuels-conjecture-December-11-2026), with [independent verification status](https://math.mit.edu/~drew/schanuel/). No new ordinary matrix multiplication exponent, finite tensor decomposition, or measured hardware speed is claimed. The exact graph law does not extend here to an exact higher-order hypergraph formula beyond the leading correction.

## Reproduction

Run `bash replay.sh` here. Five deterministic exact finite controls check cut profiles, nested critical partitions, balanced shared-label cores, rational trimming and quadratic inequalities, contact and radical identities, compatible heavy cuts and rainbow grouping. Each output JSON must match its pinned bytes. These checks complement the proofs; they do not prove the imported preprint results.

Developed and independently checked within the project research team.
