# Exact integer rank seventeen for the D961 exceptional core, and a distinct integral 49-tape

The full D961 exceptional integer residual (32 specified trace-one exterior atoms subtracted, 1,207 nonzero entries in 16×16×16) has **ordinary rank exactly 17 over Z**. Reduction and F424 give ≥17. The new exact witness in `f429-replay/verify_F429_D961_integer17_and_M4_integer49.json` supplies the 17 integer products. The checker verifies all 4,096 full Laurent-independent integer coefficients, not only the 8³ projection or arithmetic modulo a prime. The witness comes from one F428 binary upper by 2-adic lifting and exact reconstruction at modulus 2^8; correctness is simply the standalone exact integer replay.

The D961 exceptional Z tensor is **not the distinct D1069 integral rational-base tensor** over Z or Q. They reduce to the same full binary tensor, which has ordinary binary rank17 and binary split border≤16 (F425/F428). D1069's rational-base tensor has upper16 over Z[1/2]; its fixed F428 17-slot pattern was lifted to 2^48 in a separate scout but no small rational reconstruction was obtained. No Z-rank upper for D1069's distinct fixed residual is claimed here.

D961's 32 exceptional exterior projectors in D956 at slope one are individually integral trace-one rank-one matrices. Factoring each over Z by primitive column and Bézout, and regrouping its adjacent physical vertex factors, gives 32 integral exterior atoms of the original cyclic target. Adding them to the new 17-core gives an explicitly verified **49-product algorithm for 4×4 over every associative unital ring**. This is a new fixed layout, not a rank improvement on Strassen², not a 48-product construction, and not a completion on every nondegenerate exterior torus. It has maximum absolute coefficient two and the following physical rank-triples over Q:

| Profile | Number |
|:---|---:|
| (1,1,1) | 32 |
| (2,2,2) | 11 |
| (2,2,3) | 1 |
| (3,2,2) | 1 |
| (3,3,3) | 1 |
| (2,1,2) | 1 |
| (2,3,2) | 1 |
| (1,2,2) | 1 |

In particular physical orbit permutations/rescalings/local matrix-multiplication isotopies cannot turn it into a literal two-level Strassen Kronecker formula (even with independent 2×2 inner isotopies per outer slot): those individual matrix ranks are products of local ranks 1 and 2, so never three, whereas ours has several rank-three physical factors. This only distinguishes that subclass, not all known integer rank49 formulas.

Replay: `python3 f429-replay/verify_F429_D961_integer17_and_M4_integer49.py`. The output is pinned 74e72e547c81867a3f089b761ab6dd5ac1f1e86cc2272afb4fb8db8f940a058d. It reconstructs the source exteriors from D956's unit-slope limits, verifies their trace, integrality, and rank-one factorization, then independently verifies the exact residual and dense cyclic target. The order of product inputs is unchanged: a valid tensor identity with central integer coefficients evaluates only left-times-right input pairs.
