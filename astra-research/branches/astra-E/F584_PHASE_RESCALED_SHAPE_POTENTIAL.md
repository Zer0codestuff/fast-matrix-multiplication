# F584. Phase-rescaled shape potential allows macroscopic expansion

A change-of-units reduction strengthens F578/F583 and gives exact tests with a paid child *larger* than its parent. It is not a new scalar PF theorem. Assume all phase prices for shape x refer to exact ordinary products, with unchanged classical cutoffs and exact paid sums.

## 1. Reduction

Assign each phase s a fixed scalar a_s>0 and measure normalized shape as X=a_s x within that phase, where x is the physical log-shape. An original phase profile U_s becomes V_s(X)=U_s(X/a_s). Let Q be a common positive linear form on the rescaled shape. Require:
- Every microscopic phase transition s→t has a_t≤a_s.
- Every macro shape map T_e from s to t satisfies a_t Q(T_e(x))<a_s Q(x) for interior x, with uniform positive margin on compact sets. For the F583 contraction rate require the same with a uniform factor rho<1.
- The true model has finite real recursion / compatible thin cost assumptions, e.g. the shifted microscopic finite Lyapunov condition for edges with equal phase scale. Edges with strictly shrinking normalized potential automatically satisfy a large-shape cut condition when their actual asymptotics are uniformly accurate there.

If a_t=a_s on a microscopic edge, its transformed shape displacement is a_s d_e, ordinary microscopic. If a_t<a_s, the original same-scale microscopic call has transformed child shape
```
X_child = (a_t/a_s) X - a_t d_e/L + o(1/L).
```
This is now a **macroscopic** child of normalized map (a_t/a_s)X, multiplicity one, beta=0. The transformed map of an original macro is T'_e(X)=a_t T_e(X/a_s), with coefficient beta'_e(X)=beta_e(X/a_s). The exactly same action, cost and phase graph therefore satisfy F578 after reclassification. If scales range over finitely many phases, all strict micro cross-scale ratios are uniformly <1. F583 then gives contraction in weighted profile norm (equivalently measuring each phase in its rescaled shape). Face bounds after rescaling become f_s(X)=f(X/a_s) and upper bounds S_s(X)=S(X/a_s); F574/F578 require only that the upper/lower envelopes agree on the face **within each same phase**, not that different phases have identical prices there. Every doubled comparison is in the same phase first and thus this change of units is valid.

This allows some macros with Q(T_e(x))>Q(x) in the physical shape. For scalar homothetic factors alpha_e, existence of a_s is exactly: every directed cycle containing at least one macro has product of its macro factors <1 (ordinary micro graph scales 1), assuming finite phase graph. Necessity follows by multiplying inequalities; sufficiency by logarithmic difference constraints on the finite simple cycles, adding the same small strict margin on macros. If all alpha_e are rational/algebraic and algebraic exact arithmetic is desired, one can take rational phase scales: collapse SCCs of only microscopic edges (which require equal a), add small margins to every remaining cross-component micro edge as well, and approximate any strictly feasible positive scale vector by rationals on those collapsed variables. This maintains every strict macro and micro cross-component comparison. As in F581 geometric exponents transformed by phase scale retain algebraic bases when the original bases and scales are algebraic/rational as required. In scalar weighted price coordinates use p_s/a_s and a contraction rate max alpha_e a_t/a_s for actual macros, also including newly macro reclassified edges a_t/a_s.

## 2. Physical expansion fixture: both phases use the macro cycle

At size 2^d, A optionally pads the full product to size 2^ceil(101d/100), calls B there once and crops its product. Thus alpha_AB=101/100>1, beta_AB=0. B optionally pre-unrolls floor(d/2) levels of Strassen, labeling all 7^floor(d/2) leaves A at size 2^(d−floor(d/2)). Thus alpha_BA=1/2 and beta_BA=log_2(7)/2. Both may stop classically, and use that stop at a sufficiently small fixed size so B's transformed decrease survives ceiling errors (take d≤8 as base). A/B are exact ordinary products: A is zero padded, B is physical Strassen. With phase scales a_A=4,a_B=3, transformed macros shrink by 303/400 and 2/3, respectively; the actual small-size cutoff prevents a rounding cycle. A expansion is real, rather than a notational relabel.

The fixed cyclic policy equations give
```
p_A=(101/100) p_B,
p_B=(log_2(7)+p_A)/2,
p_B=(100/99)log_2(7),    p_A=(101/99)log_2(7).
```
Both are <3, so at optimum no phase uses the classical stop as stationary main action; F581 on the rescaled variables proves the cycle is optimal in this restricted palette. It is deliberately slower than pure Strassen, which is not an allowed A/B stop, and only falsifies necessary physical size decrease per phase edge. `F584_verify_expanding_macro.py` checks the Strassen tensor and exact integer finite dyadic recurrences. The bases' polynomial relations are exact even though floating log summaries are descriptive.
