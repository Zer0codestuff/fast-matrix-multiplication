# Unbounded catalyst requirements at a fixed ordinary multiplier width

Fix any n≥2, including n=2. For every integer r≥0 put k=3+2r. Let S be k copies of MM(n,n,n). Let T contain these k+1 packets:

    MM(n+1,n,n−1), MM(n−1,n+1,n), MM(n,n−1,n+1), MM(1,1,1),
    plus r copies each of MM(n−1,n,n) and MM(n+1,n,n).

All three dimensions on both sides are k n². Every convex aspect test passes without a catalyst, and every nontrivial moment test is strict in every orientation. The gaps in the three sums of squared multiplicities are (2r+3,3,3), all positive. Unlike the equal-count cases this family is not ruled out by the packet-count theorem.

Suppose **any arbitrary nonzero tensor** C enables the fully saturated border conversion. Then, writing d₁,d₂,d₃ for its concise mode dimensions,

    dim Z(C) ≥ (k+1)/2,        d₁ d₂ d₃ ≥ ((k+1)/2)².

In particular the largest catalyst mode grows at least as k^(2/3), despite the fixed ordinary primitive width. If the centroid is semisimple, **every** mode is at least (k+1)/2. With no semisimplicity assumption, a second bound from the pair commutants makes every mode grow at least as n sqrt(r/3). These are lower bounds on any possible catalyst, not an existence claim.

## The centroid obstruction

Let z=dim Z(C) and h be its number of primitive idempotents. For each primitive idempotent let x_j be its positive represented rank on catalyst mode 1, corresponding to the ab coordinate of a base packet. Work after scalar extension. Choose a prime p dividing n and a catalyst label j with smallest p-adic valuation of x_j.

By the [centroid-lattice grouping theorem](CATALYST-MONOIDAL.md), the target’s (k+1)h primitive centroid blocks partition into at least (k+1)h−z nonempty matched groups: the packet-count difference is one. The generic/source groups give a partition of the source primitive blocks, and every matched group has the same ab-mode dimension on both sides.

For the selected target catalyst label j, **none of its k+1 target blocks can be a singleton group**. In the source all primitive ranks in this mode are multiples of `n²·p^(valuation_p(x_j))`, and the same is true of any group sum. On the target, each base ab width is 1, n(n−1), n(n+1), or n²−1, each having p-adic valuation strictly below that of n². Its product with x_j thus cannot match a source group. This argument uses ranks as positive integers, so it is independent of the coefficient field's characteristic.

In a partition of N items into g groups, at most 2(N−g) items lie in nonsingleton groups: each group of size m≥2 contributes m≤2(m−1). Here the surplus N−g is at most z, and there are at least k+1 nonsingleton items. This proves `2z≥k+1`. The [centroid Loomis–Whitney bound](CATALYST-CENTROID.md) gives `d₁d₂d₃≥z²`. If Z(C) is semisimple, z=h and every mode has at least one rank dimension for each primitive idempotent, giving the asserted linear bound in every mode.

## Pair-algebra complement

Consider the pair commutant orientation with base multiplicity b. Its sum-of-squares gain is 3. In the two groups of r new packets, the width a equals n±1 and the multiplicity b is n. Choose a catalyst simple quotient label minimizing the p-adic valuation of the corresponding primitive rank in that width. The [private-slot budget](CATALYST-RADICAL.md) forbids a private type in each of these 2r target blocks. Every such block has matrix size at least n in the semisimple quotient. Its total codimension cost is at least r n², hence that pair commutant has dimension at least r n²/3. The c orientation is the same. Their faithful representations cover all three catalyst modes, so each dimension is at least n sqrt(r/3). On the shared mode, cross-commutation gives the stronger combined bound `floor(d²/4)+1≥r n²/3`.

For example when n=2 and r=1000, the base uses k=2003 primitive calls versus 2004 target packets at equal dimensions. Any arbitrary border catalyst needs centroid dimension at least 1002, and one mode at least 101; a semisimple-centroid catalyst would need every mode at least 1002.

Replay: `python3 -B catalyst_fixed_width.py | cmp - catalyst_fixed_width.json`. The independent checks enumerate group-size profiles, verify the divisibility and all-mode saturation for finite families, and recompute the stated bounds with integer arithmetic.
