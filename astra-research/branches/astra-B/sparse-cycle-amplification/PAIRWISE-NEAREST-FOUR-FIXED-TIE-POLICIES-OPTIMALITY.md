# The 1/8-RMS-variance schedule is optimal among all fixed four-mode nearest binary trees

In the homogeneous exact-grid seeded residue model (2362c35f…, and the pure-tree transfer ff4b0fe8…), allow each binary node its own **predetermined** nearest tie rule: ties-even, ties-odd, ties-up or ties-down. Nodes can use arbitrary heterogeneous mixtures of those four deterministic modes, but their choices are fixed before seeing the counts. Then a tree using only ties-up/down attains the **minimum finite-height variance**, regardless of the signs chosen. If the seed residual variance is V₀ and x₀=|1−2 Pr(seed odd)|, the optimum at height L≥1 in root ulps is
 
    V_min(L)=1/8+(V₀−1/8)·2^(-L)−x₀^4·2^(-L−3).

In particular the alternating-level mean-canceling construction 8c77f69a… attains asymptotic min MSE and variance 1/8. The earlier variance .20711 was optimal only within the smaller class of fixed parity-target rules. The lower bound does not apply when the direction or parity target is chosen by looking at prior parity/error signals, or with extra exact side information such as the grouped tie planner df5668fa…. Uniform transfer up to o(1) holds in the actual high-resolution pure positive setting with the same arbitrary fixed upper assignments. This is not a generic rounding-policy lower bound on arbitrary trees or binades.

## 1. Conditional mean independence, not full error independence

Use the residue property that each input counter's remaining high bits are uniform conditional on its parity and all errors already revealed below. This is preserved for either fixed parity target or fixed direction target: the parity/sign decisions use only the next sum bit, and conditioning it leaves unused bits uniform as in 2362c35f… and ba200d51…. Let T=(1−ε x₁x₂)/2 be the probability of a tie for children with parity bias magnitudes x₁,x₂, where ε=1 for aligned biases and −1 for opposing biases. Write E_i for a child's normalized accumulated error at its own grid. Its expectation conditional on its parity is the same as its unconditional expectation, by induction:
- It holds at the base for ordinary uniform exact seeds (the normalized residual is symmetric conditional on rounded parity; pair each numerator with its reflection about that counter). For pure upper residue analysis simply ignore the below-b residual, starting at V₀=0; the below-b contribution later vanishes.
- At a fixed parity target, the conditional child mean sum is unchanged when revealing the new parity (which depends only on child parities and the fresh bit). Direct error has mean zero even in the forced target parity: half-step sign is fair and nontie direct error zero.
- At a fixed direction, the new output parity is fair independent of child lower transcripts and its own direct error, so the same property is preserved (the node can have nonzero unconditional error mean).

Disjoint children are independent. In particular a direction node's direct error, whose expectation depends on the tie event, has zero covariance with the children's centered accumulated error; parity-target nodes already have conditional mean-zero direct error. If V₁,V₂ are the child variances, the two types therefore give the exact updates
 
    fixed parity:     x′=T,    V′=(V₁+V₂)/4 + T/4;
    fixed direction:  x′=0,    V′=(V₁+V₂)/4 + T(1−T)/4.

The means of the signed direction policies can differ but all variance identities hold unchanged.

## 2. A sharp universal potential inequality

Put B_h equal to the all-direction tree's variance at height h. At the first stage the identical seeds have T=(1−x₀²)/2, and all-direction has B₁=V₀/2+T(1−T)/4. A parity-target first node instead adds T²/4 of variance and gives x′=T. Thus V≥B₁+x²/8 holds at height one for either type. Each later all-direction stage has unbiased parity magnitude zero at all its children, so B_(h+1)=B_h/2+1/16. This gives the closed form in the statement.

Inductively assume V_i≥B_h+x_i²/8. Write z=x₁x₂ and use x₁²+x₂²≥2z. At a direction node,

    V′−B_(h+1) ≥ (x₁²+x₂²)/32 − z²/16 ≥ 0,

since 0≤z≤1 and x′=0. At a parity node,
 
    V′−B_(h+1)−(x′)²/8 ≥ z/16 + T/4 − 1/16 − T²/8.

For aligned biases T=(1−z)/2 this is (1−z²)/32≥0; for opposite biases T=(1+z)/2 it is that same nonnegative term plus z/8. Thus the potential V−x²/8 is always at least the all-direction baseline. Equality of the actual variance is attained by taking all directions, and there is no need to assert uniqueness.

For height L→∞ one can balance the signed direction means to zero as in 8c77f69a…: split the first level equally upward/downward (its same seed tie probability is common to all nodes), then choose the remaining levels' signs to cancel their sum. For an odd number ≥3 of remaining levels, one non-root level with multiple nodes may be individually halved between the directions and all other levels paired; for even count take alternate whole levels. This achieves the variance lower as MSE as well. A randomized schedule independent of operands and fixed before reading them is just a mixture of fixed schedules, so it cannot lower variance below the minimum (by total variance).

## 3. Physical transfer and replay

In the pure positive tree, the upper residue coupling from ff4b0fe8… works uniformly across predetermined policies because every rounding is nearest and every tie map commutes with the even-period shifts. Whether its rule uses direction or parity is irrelevant to the stationary grid guard. The centered upper moments are uniformly bounded by the geometric within-level estimates (per level disjoint subtrees independent with arbitrary fixed rules), even if some policies have a large nonzero signed bias. Consequently the difference of centered fixed moments can be transferred at o(1) uniformly over schedules using the coupling-plus-uniform-moment argument: first compare centered means as in ba200d51… §2, then apply Hölder to centered squared differences on its exceptional event. The unchanged below-b ordinary physical residual has vanishing L² norm in root ulps. Thus the fixed-policy lower for the upper variances remains a physical asymptotic lower, and the balanced all-direction policy attains it.

The deterministic fixed modes at each node do not include combining an absolute-direction rule with a parity-target rule conditional on that node's observed lower transcript. Such mixtures can correlate the error conditional mean with output parity and the proof must not be extended to them without further work.

Run python3 verify_pairwise_nearest_four_fixed_tie_policies_optimality.py. It exhausts reachable variance/parity states at small depths with all four modes and several seed biases, checks exact local moment recursions using independent residue counts, and verifies the all-direction variance closed form. No comparison to unrelated rounding or summation algorithms is implied.
