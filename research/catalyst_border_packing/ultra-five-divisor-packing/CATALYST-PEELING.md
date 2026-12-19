# Every strict aspect-moment test can pass while every tensor catalyst fails

Here is a pair of ordinary matrix-product sums with equal outside dimensions:

    S = MM(1,16,16) ⊕ MM(1,20,5) ⊕ MM(2,48,3),
    T = MM(4,1,2) ⊕ MM(12,2,1) ⊕ MM(1,8,1) ⊕ MM(3,32,2).

Their outside dimensions are (132,27); the source and target middle dimensions are 500 and 76. Every nontrivial inequality in the [complete moment characterization of profile catalysis](CATALYST-NONGRID.md) holds **strictly**. An ordinary catalyst of dimensions (2,3) clears every convex profile inequality. Nevertheless **no nonzero arbitrary tensor catalyst** enables `S⊗C → T⊗C`, even as a border restriction. This result separates fractional/spectral feasibility from actual catalytic restriction, even away from equality in every strict power and logarithmic test.

## Equal extreme sectors survive a border restriction

Suppose arbitrary saturated S,T have the same largest aspect r, and the same total weight at that aspect. Let C be any proposed nonzero catalyst, trim its unused coordinates, and let λ be the *first* positive breakpoint of its canonical profile. This breakpoint exists by concision, and its quotient C₁ is nonzero.

The first breakpoint of either full product profile occurs at t=λ/r. The only contributions come from the base packets of maximal aspect r and the first layer of C. Other base aspects are smaller and other catalyst slopes are larger, so the inequality is strict for every other combination. Immediately before the first breakpoint, both canonical flags are the zero pair; at the breakpoint, the greatest pair has matching domain and range dimensions on the two sides because their extremal weights agree. Both full-source and full-target objective values are zero there.

Transport the full-source greatest pair along a border family of actual restrictions. Its limit is admissible for the target, maximizing with the same dimensions as the greatest target pair. Therefore it equals that pair. The induced graded restriction exists from the extremal base source tensored with C₁ to the extremal base target tensored with C₁, by taking the restricted tuple in adapted bases. It is not necessary for the other slopes of the source and target to match. The analogous last-breakpoint statement, using least pairs and quotienting by them, holds for a common smallest aspect with matched total weights.

## Apply the peeling rule

In the given S,T, the largest aspect is 16. The maximal source packet `MM(2,48,3)` and maximal target packet `MM(3,32,2)` both have weight 6 there. Thus any proposed catalyst would give a border catalysis on that single pair. The outside dimensions of this pair agree, and the common width ratio is 48/32=3/2. By [single-packet arbitrary catalyst cancellation](CATALYST-CANCEL.md) no such catalysis exists.

Meanwhile the added maximal packets cancel **as weighted aspect measures**, so the signed weights and hinge polynomial remain those of the [positive mixed-aspect example](CATALYST-SPECTRUM.md). Its nonzero hinge polynomial is `4(1−x+x²)`, strictly positive at every positive x, and the ordinary profile catalyst `MM(1,1,1)⊕MM(1,1,2)` still removes every spectral obstruction. What it cannot remove is the integer restriction on the isolated extreme sector.

Replay: `python3 -B catalyst_peeling.py | cmp - catalyst_peeling.json`. In addition to independently checking the equal extreme weights and exact convex profile pass, the replay enumerates all canonical integer layer profiles on outside dimensions at most nine and checks the predicted first-grade labels and dimensions. The proof covers arbitrary sizes and every characteristic.


## Even the three variable dimensions do not close this gap

There are a **yes instance and a no instance with identical weighted aspect measures and identical source and target variable dimensions**. Instead of the extremal packets above, use

    U = MM(3,16,1) ⊕ MM(1,32,2),
    V = MM(1,16,1) ⊕ MM(2,32,2).

Both have aspect 16 at weight 5. Their three variable dimensions, in outside-outside-middle order, are identically (80,5,80). The instance `S_mixed⊕U → T_mixed⊕U` is exactly catalyzable by retaining the common U tensor and using the explicit earlier catalyst on the mixed part. The instance `S_mixed⊕U → T_mixed⊕V` is impossible under any arbitrary border catalyst. Peeling isolates U→V. As their aspect measures agree, [catalyst replacement](CATALYST-ASPECTS.md) would supply an exact ordinary catalyst. But all three variable dimensions of that replacement conversion are saturated, forcing equal packet multisets after tensoring; cancel the ordinary catalyst as in [the spectrum argument](CATALYST-SPECTRUM.md). This would give U=V, contrary to their displayed distinct packets.

Therefore a criterion using only the two complete weighted aspect measures and the three dimensions of each tensor cannot decide actual arbitrary border catalysis. The two instances also have exactly the same strict moment margins, not just the same signs.
