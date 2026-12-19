# Direct structured recursion with bounded aspect ratio and the exact pressure exponent

Kauers–Moosbauer–Wood, [Exploiting the Structure in Tensor Decompositions for Matrix Multiplication, arXiv:2602.11041v2](https://arxiv.org/html/2602.11041v2), already proves the generalized sum/pressure exponent through cyclic tensor powers, with a stated `exp(O(sqrt(log n)))` subpolynomial implementation factor and a suggestion to select actual recursive restrictions according to shape. The pressure and grouped tensor restriction are **not** contributions here. The following gives a simple sufficient condition for that factor to be absent in an actual direct recursive algorithm, and covers the rectangular (not necessarily cubic) outer identity.

## Lemma 1: a finite deterministic balancing criterion

Fix a verified structured linear restriction `<p0,p1,p2> ≤ ⊕_g <a_g,b_g,c_g>` over a field. Repetitions are separate summands. Set `d_g=(a_g/p0,b_g/p1,c_g/p2)` and `v_g=prod d_g`. A parent of axes `n=(n0,n1,n2)` gives child axes `a_g ceil(n0/p0), b_g ceil(n1/p1), c_g ceil(n2/p2)`. This is actual exact block substitution with padding, not a scalar-work estimate. The local extraction and output recombination cost `O(n0 n1+n1 n2+n2 n0)` with coefficient constant depending only on the finite restriction. An arbitrary joint permutation of the three tensor axes is allowed over the commutative field (cyclic reindexing and trilinear transpose reversal); apply it to the outer and every summand simultaneously.

Assume `v_g<1` for every summand. It suffices that a single fixed component order satisfies the following **nonstrict** rational inequalities for each summand:

```
   d_g[0]^2 <= d_g[1] d_g[2],    d_g[2]^2 >= d_g[0] d_g[1].
```

Order actual input dimensions decreasingly and apply the restriction with its three axes in this order at every recursion node. Write `x_i=log n_i−mean(log n)`, and `b_i=log d_g[i]−mean(log d_g)`, so `b_0<=0<=b_2`. Let `B=max_g ||b_g||∞`. For any `K>=2B`, the unrounded centered update sends `||x||∞<=K` to itself: since `x_0>=x_1>=x_2` and their sum is zero, `x_0>=0>=x_2` and `−K/2<=x_1<=K/2`. The extreme entries move inward or cross zero by at most B; the middle stays in the box because its possible jump is at most B. Resorting does not change the norm. This argument covers zero drift and ties, without a strict margin or an expected-path estimate.

For exact ceiling rounding, choose any `K0>=2B` and stop whenever the minimum side is at most L. With large L all active nodes have actual child volume at most `rho V` for one `rho<1`, since the finitely many `v_g` are <1. Suppose a path first exits the centered box `K0+1` at step m. At its earlier nodes `min n>=exp(−K0−1) V^(1/3)`, and each centered rounding error has sup norm at most `2 p_max/min n`. The last active parent has volume at least L³, and the earlier parent volumes dominate it by the reverse geometric sequence `rho^(−(m−1−j))`. The cumulative rounding norm is therefore at most `2 p_max exp(K0+1)/(L(1−rho^(1/3)))<1` for large enough fixed L. Each ideal update is a self-map of any centered box radius ≥K0, so induction by adding rounding norms contradicts the purported first exit. Thus the aspect ratio of **every** branch is uniformly bounded, including children crossing the stopping threshold.

For the special cubic case `p0=p1=p2=P` and summands with `a_g<=b_g<=c_g` in a common order, there is also a simple exact aspect constant: take any integer `K>=max_g(c_g/a_g)`. If `max(n)<=K min(n)` then `ceil(max(n)/P)<=K ceil(min(n)/P)`. After componentwise multiply, for i<j the ratio new_i/new_j is ≤ old_i/old_j before multiplying (and ≤K); the reverse ratio is ≤ `c_g/a_g<=K`. This proves the invariant **including rounding**. A common-axis single-leg grouping of **any square** base has this property by mapping its expanded axis onto the smallest current dimension.

## Lemma 2: attain the pressure root exactly for every bounded-aspect restriction

Assume a fixed policy maintains `max(n)/min(n)≤K` on every generated node, with `v_g<1`. Suppose `2/3<t≤1` is the root `Σ_g v_g^t=1`. At sufficiently large sides all children have lower integer volume than the parent; each has `V_g=v_g V(1+O(V^{-1/3}))`, and `V_g≥v_g V`. It follows that

```
 Σ V_g^t ≤ V^t + C0 V^(t−1/3),
 Σ V_g^s ≥ V^s Σ v_g^s       (any 2/3<s<t).
```

The square extraction/output overhead is ≤`C1 V^(2/3)` by the aspect bound. Choose `s` as above, and let `η=Σ v_g^s−1>0`. For the potential `F(V)=V^t−V^s`, the children sum to at most `F(V)+C0 V^(t−1/3)−η V^s`. Since `t≤1` and `s>2/3`, for a large fixed stopping threshold this loss covers `C1 V^(2/3)` (and any bounded routing overhead) uniformly. Leaves reached from an active parent have volume >1 if the chosen threshold is large enough; bounded aspect and bounded minimum make their sizes bounded. Scale `F` by a constant to cover all such leaves. Strong induction on integer volume along the admissible recursion yields `T(n,n,n)=O(F(n³))=O(n^(3t))`, exactly at the root, not merely `O(n^(3t+epsilon))`. Small initial dimensions are handled directly. No statement about eliminating the factor for unrestricted mixed-shape stencils follows from this sufficient condition.

## Explicit rational rectangular fixture

Use Perminov public `(3,4,8)/75` `results/serendipitous_base/3x4x8_m75_1f21cc0b33b87b24f0799a10a0b965560a9d130c_Q.json`. The proportional A classes have sizes 2 and 3, 15 of each. Shared A gives child ratios `(1/3,1/4,s/8)` for `s=2,3`. Assign in order `(1/4,s/8,1/3)` to decreasing input dimensions. Both inequalities in Lemma 1 are strict, for both s. The exact implemented exponent is `3t` with `15(2/96)^t+15(3/96)^t=1`, numerically `2.795942160901175…`, smaller than `2.837746770682625…` from uniform substitution and all equal-width chunk schedules on this specific seed. This is **larger** than project-local `log(14180)/log(32)=2.7583139824…`; no asymptotic record. Original exact structured sum exponent is already covered by Kauers–Moosbauer–Wood; the new part is the sorting recursion and exact complexity without the subpolynomial factor/tensor power for these sufficient classes.

The square application works for the paper's rank-153 `(6,6,6)` example `137·(1,1,1) + 8·(2,1,1)` (original dominant single leg), with aspect ≤2 at every child. We do not assert that the improved `117+18` example uses a common single leg without inspecting its actual structured restriction.

Audit fixture: `F83_verify_structured_balance.py` independently verifies all 9,216 exact rational Brent coefficients and the blocked sum, with 1,446 reachable integer shapes in a finite test (observed aspect at most 12/7; used as a smoke test, not the proof). SHA and all group memberships in `F83-RECTANGULAR-348-EXACT-BALANCED-CERTIFICATE.json`.
