# F576. Shape regularity and a certified stability inequality for F574

Separate corollaries of the vector joint-contact theorem. Keep the same phase graph, the same labelled action set and child incidences, and exact admissibility when all sides exceed a fixed threshold. Statements below compare S(x)=sum x_i at the same fixed field and exact no-sharing cost model. Treat outside prices carefully where stated. Neither inequality concerns unrestricted MM outside the specified templates.

## 1. Shape monotonicity and coordinatewise 1-Lipschitz exponent

Assume every terminal or opaque external price exponent in the model is coordinatewise nondecreasing and increases by at most the sum of the coordinate increments. In particular this holds when the only stop is classical and there are no opaque outside prices, because all children can be included as ordinary states. Then every U_s satisfies
```
0 ≤ U_s(y)−U_s(x) ≤ sum_i(y_i−x_i)    whenever x≤y coordinatewise.
```
In the classical-stop-only case without opaque external costs there is the stronger lower bound
```
sum_i(y_i−x_i)−max_i(y_i−x_i) ≤ U_s(y)−U_s(x).
```
Thus every smooth test slope at an interior upper/lower contact, for any component, has p_i∈[0,1]. The stronger multi-coordinate conclusion does not claim that every jointly increasing direction achieves its classical price.

**Tree-copy proof, applicable with bounded padding and temporary growth of an axis.** Fix L, root shapes with normalized logs tending to x≤y and the same phase, and write δ=y−x. Compare an optimum tree rooted at one with a valid copied tree from the other by following the same action labels. Stop the copy on the first shared ancestor where either previously aligned shape has min side < exp(eta L), for some fixed eta>0. All preceding parents have min side ≥exp(eta L); each coordinate of their children is at least c exp(eta L) for fixed c>0. Along every copied path, the displacement errors at both sizes are O(exp(−eta L)) per step, and there are O(L) steps by the positive shape Lyapunov bound. Hence throughout the finite shared tree, including cut nodes, the large-minus-small normalized log-shape difference is δ+o(1), uniformly over all nodes. No monotonicity of the integer padding function is needed. Truncate earlier if an original terminal is reached. All phases at corresponding nodes agree; if an opaque external child is evaluated, use its known exponent and uniform interior accuracy unless its parent was already cut.

Small to large: at a cut node some coordinate of the small source is ≤eta+o(1) (if the large side crosses first use δ≥0 and the alignment). The original subtree of the small node costs ≥ max-face by exact flattening. Replacing the aligned large node by its classical cost therefore costs at most exp(L*(S(δ)+eta+o(1))) times that source subtree. Original exits reached above the cut are handled by uniform convergence and the assumed upper shape-price inequality; the same bound holds. For comparison with outside action summands, each summand contributes positively to the original action and is compared at its aligned opaque child shapes. The replaced subtree costs and original exits are disjoint, so the common multiplicative bound applies to their sum, not once per depth. Take L→∞ then eta→0.

Large to small: at a cut node some coordinate of the large source is ≤eta+max δ_i+o(1). The small classical price divided by the original large subtree price is at most exp(L*(-S(δ)+eta+max δ_i+o(1))); this is ≤exp(L*(eta+o(1))) since δ≥0. Original terminal/external costs above the cut are nondecreasing, giving the weak lower inequality. With only classical prices they have exact volume-ratio cost exp(L*(-S(δ)+o(1))), giving the stronger lower inequality at the same time. For x or y on the boundary, one can either cut right at the root and use the same squeeze, or first use both strictly interior and shift by a common small positive vector and apply F574 continuity.

## 2. Stability of shape exponents under finite changes of edge ratios

Consider two models with the same labelled phased children, and same classical-only stopping. Assume both satisfy F574 and every edge in both has volume decrease at least sigma>0. Write d_e and d'_e for corresponding logarithmic displacement vectors and D=max_e ||d'_e−d_e||_1. Then
```
|U_s(x)−U'_s(x)| ≤ (D/sigma) S(x).
```
There is an identical weighted version with S replaced by Q=q·x if both models have a positive Lyapunov certificate with the same q and margin sigma and possibly different offsets lambda. Use the certificate of the upper model in that direction, and the certificate of the lower model when reversing roles. D is still the norm in raw shape coordinates. This compares exponents, not finite-size ranks, arithmetic constants or speed.

**Proof.** In F574 comparison use upper profile u from the primed model and lower v from the unprimed, and perturb u downward by eps*S+tau/(R−S), with eps>D/sigma, tau>0. Repeat the same doubled-variable maximum and extract the lower block B. At its local lower joint contact, p∈[0,1]^3 by §1, even if the contact was generated by doubling; the upper test has slope p+c*1, c≥eps. The *support* of each closed row is unchanged. For each term,
```
exp(−(p+c*1)·d'_e) ≤ exp(D−c*sigma)*exp(−p·d_e).
```
For the weighted case do exactly this after diagonal similarity by exp(−c lambda'_s), and use the primed weighted Lyapunov margin. Thus the same policy admissible for the upper test has spectral radius strictly below the lower block's bound 1. As before this contradicts the upper test. Take tau→0 at an arbitrarily large fixed R, and eps↓D/sigma to obtain the one-sided bound, reverse for the other. The argument does not require equicontinuity across scales, an active-palette gap estimate, or any uniform irreducibility.

If known outside/terminal exponents are only perturbed by at most beta uniformly in the region under consideration, and the shape bound in §1 is still known for both systems, subtract additionally beta from the upper perturbation. Then any lower-admissible paid outside child or stop crosses the same strict comparison gap, giving the same estimate plus beta on that region (use the region wide enough for the blowdown proof). For pure recursive systems no such extra assumption is needed.

## 3. Use and limitations

- This gives explicit control of replacing an action palette's log ratios by close rational-grid ratios in an abstract paid recursion model: assuming the modified model still has the same face/cutoff and shape-Lipschitz hypotheses, use grid displacement error divided by certified Lyapunov margin. It does **not** make a rounded stencil an exact physical MM algorithm.
- No rate for the finite-grid-to-continuum limit is claimed, and no global comparison between different slot sets or different numbers of branches is implied. A quantitative finite-size rate, or an algorithm for approximating the vector profile with certified upper/lower PDE barriers, is a further target.
