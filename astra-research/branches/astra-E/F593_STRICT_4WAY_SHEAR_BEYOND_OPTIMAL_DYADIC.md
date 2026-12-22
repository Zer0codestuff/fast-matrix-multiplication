# F593. Exact 4-way prefix shear beats the optimal dyadic algorithm on the natural mask

**Verified constructive separation on the same physical family as F589/F590.** On size n, a recursive exact 4×4 block stencil achieves exponent

    (1/2) log2((45+sqrt(1345))/2) = 2.675904624480945...

versus the proved optimum log2(4+sqrt(6))=2.689185024927220... for **any** local dyadic bilinear stencil on F590’s fixed most-significant-bit partition with those inherited masks. Separation 0.013280400446275... in asymptotic arithmetic exponent. No change of input/output masks, dummy products, external padding benchmark, or dependence on coordinate compression. The new stencil is still built from exact small Strassen/classical identities, but the prefix shear rearranges a *two-bit packet* before the first local cut. This is a genuine escape from the proved locally optimal dyadic regime, not a claim about unrestricted sparse MM optimality or dense omega.

## Recipe

Take two physical prefix bits per index (row i, inner k, col j), leaving the lower bits as the suffix subproblem. Use the same three masks as F589: consecutive symbol 00 forbidden on A(i,k), 10 on B(k,j), 11 on C(j,i). The phase is the physical previous-bit memory q. Tensor factors in this note are row-major trace coefficient arrays.

- At q=0 use axis permutations IDs (5,5,5) in lexicographic permutations of (0,1,2,3). Each such permutation sends algorithmic block label bits (b₀,b₁) to physical (b₀ xor b₁,b₁); thus the actual first cut mixes two physical prefix digits, while suffix memory still uses the **physical** final digit. The rank-seven outer template ID is 1 in the pinned F588 full-support atlas (with classical inserted as ID 0). Sort its seven terms by support triple; use inner classical for the first term and template 12 for all six remaining terms.
- At q=1 use permutations (0,4,0), classical outer, inner IDs (0,0,11,11,0,0,11,0).
- At q=2 use (4,0,0), classical outer, inner IDs (0,0,0,0,1,1,0,1).
- At q=4 use (0,0,4), classical outer, inner IDs (0,0,0,4,0,4,0,4).
- At q with at least two remembered markers use two standard F590 levels (they are not reachable under the four-state optimal new route, but exact witnesses included).

At both levels these are full exact ordinary coefficient stencils over Q. Form their nested coefficient products, permute the two-digit block indices back to the physical order, then erase only positions forbidden by the two-digit physical mask. The remaining support determines the union suffix flag as before; no assumptions about a phase for the *algorithmic* first permuted digit are made. Discard factors/terms that became zero. The procedure is exact regardless of the internal choices: at each stage it is just a block bilinear identity followed by an exact tensor projection. All recipe terms are pinned as sparse rational runs in F593_HYBRID_STRIDE2_FMMQ.json; regenerated from actual gauge matrices by F593_materialize_stride2_masks.py (not inferred from a support-only coefficient guess).

## Recurrence and exactly proved exponent

The four reachable states are q=(0,1,2,4). The distinct paid-child counts per stride are

    [[26,6,6,6],
     [18,9,5,5],
     [18,5,9,5],
     [18,5,5,9]].

Other q states also map into these types. The first row uses 44 surviving terms at 4×4 versus 46 in the inherited two-level dyadic optimum, but rank count alone would not prove the asymptotic separation; the child-price recurrence does. The symmetric quotient for root versus the one-marker states is [[26,18],[18,19]], with trace 45, determinant 170 and discriminant 1345. Positive irreducibility/Perron comparison gives stride growth rho=(45+sqrt(1345))/2. An odd bit length uses one ordinary level as terminal padding, affecting only constant factors. All fixed stencils have O(n²) local linear formation/scattering work; rho>16 makes depth aggregate arithmetic cost Theta(rho^(m/2)) likewise. Numeric values are logs of the proved algebraic rates. To see the separation exactly, rho<(4+sqrt6)^2 follows from sqrt1345<16sqrt6−1 by squaring (equivalent to sqrt6<6).

This is a separation against **all possible bilinear rank, any local recompression, and any adaptive choice at each 2×2 node** in the fixed original dyadic partition, because F590 supplies that lower bound. It is not a separation against dyadic algorithms that themselves change the physical bit partition by a two-bit shear before the first cut; the recipe is precisely such an escape from the smaller model. Larger 4×4 or deeper stencils may further improve this rate; no optimality claim in that larger class.

## Verification and search limits

- Exact materialized every phase q, all 8×4,096=32,768 Brent scalar coefficients of the projected 4×4 trace tensor over Q. F593_STRIDE2_EXACT_ALL_PHASES.json records the actual transition matrices and finitary counts; F593_HYBRID_STRIDE2_FMMQ.json is the physical coefficient witness.
- Prior exploratory F592 scout checked 24³ physical index permutations against all 1,197 classical/full-rank-seven outer supports and all corresponding inner support choices per surviving outer product, on the four marker-symmetry representatives (0,1,3,7). Per representative: 16,547,328 outer/permutation evaluations, cached inner optimizations, floating screen only. Selected formulas have been independently materialized as just described; **no exhaustive exact optimality claim is derived from the float screen**. A fixed per-child reshuffle independent of prefix, masked stencils not extending full rank7, or unrelated non-hierarchical 4×4 stencils were not all tested by that scout.
- F591's two-level unpermuted exact 46-term policy had no pair-span dependencies in any of the three legs; the gain here is from block geometry, not a hidden ordinary pair merge.
- No priority claim absent broader search and no unmasked/sparsity benchmark beyond the exactly controlled mask family.
