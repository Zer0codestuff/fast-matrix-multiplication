# Independent pattern palettes, adversarial tile classes, and a sharp uniform comparator

Local addendum to DENSE-TILE-PERIODIC-COVER-OUTPUT-OPTIMAL-SEPARATION.md, with its notation. The repeated cover need not repeat even one particular quotient graph. For every (m,s) in the earlier statement there are P=2^floor(L/200) independent quotient pattern tables, and **every arbitrary choice** of one palette label separately at each macro pair and each left sheet gives a connected Q-regular mask, all the same width, work, product bound and restricted dense-call separation simultaneously. The palette is sampled in expected O(E) word operations with a high probability guarantee of the lower comparator; upper results and connectedness hold even on failure. Only the palette is fixed. A caller may choose the assignment after seeing all tables, and may give no regularity or lower bound on class sizes. This changes neither scope to C4-free nor to unrestricted rank.

## 1. Physical graph, delivery surface, and conditional sampler

Let χ(I,J,γ)∈[P] be arbitrary, and for each c∈[P] independently sample the D permutation σ^c_{a,x} for each base edge (a,x). The edge formula of the original note becomes

    (a,i,γ) → (x, σ^{χ(I(a),J(x),γ)}_{a,x}(i), τ_{I(a),J(x)}(γ)).

Here τ is still identity except at one designated macro pair, where τ is the full sheet cycle. For a fixed left vertex and opposite base label x the physical edge is unique; for a fixed right vertex and opposite base label a, invert τ to determine γ, then read the class χ and invert its D permutation. Thus no collisions or irregular right degrees arise even if patterns are chosen adversarially per sheet. For a fixed macro pair and sheet, x,a range over their whole tile, so exactly one local lift pattern is used and the full signed tape of the original note is available.

Choose the nonspecial tag-cycle 4-walk to lie entirely within a **single** nonspecial macro pair. In every pattern table choose three of its edge permutations uniformly, choose a uniform full D-cycle, and solve its last permutation. Let e* denote the literal base edge key solved in every pattern. In a fixed sheet the tag loop stays in that macro pair and has one χ value on all four edges, so it remains a full D-cycle for any choice of χ. The independent sheet generator has the same sheet holonomy as before and any incidental tag holonomy is harmless. The path-lift proof of connectedness goes through. The rest of the table (including the other three cycle edges) is genuinely independent before the solved edge is filled; there is no exponentially unlikely event on which the later lower proof relies.

## 2. A simultaneous envelope without an exponential probability loss

Ignore the solved edge key e* temporarily. Form the **multigraph union** of all P lifted tables above the other literal edges on the 2QD quotient vertices. Its rectangle X is a sum of independent hypergeometric variables over base keys **and palette tables**. With real z=1+D/(P w), the bound in the original proof is

    E z^X ≤ exp(P(z−1) A B'/D) = exp(A B'/w).

The union bound over all quotient rectangles and all w≤W as before gives, with high probability, the simultaneous envelope

    e_union(A,B') ≤ [A B'/w+8(A+B')ln(2QD)] / ln(1+D/(P w)).

This statement is about the multigraph union and hence covers its simple support as well. The physical mask need **not** be a cover of any member. Instead, above each quotient edge pair ((a,i),(x,j)), all its actual physical edges belong to the same partial sheet matching γ↦τ_{I(a),J(x)}(γ), independently of χ and how many tables include that pair. Therefore the exact earlier layer-cake inequality with min(l,r) applies against the union (once per quotient support pair, or the larger multigraph count). Add back the one solved base key e*: over **all** tags and sheets above its base vertices, it gives one partial physical matching between the two relevant rectangle sides, hence at most min(A,B') more edges, not P·min(A,B'). This recovers the dense-call bound with the same order of constants since

    log₂(D/(P W)) ≥ (.05−.005−.04)L−O(1) = .005L−O(1).

The added physical matching term contributes at most one efficiency unit, by the Ah,B'h flattenings, which is absorbed by the earlier O(m/u). Every χ gives that same simultaneous bound, including choices made adaptively from the table. Failure probability is the unconditioned hypergeometric union probability on all the **unsolved** entries; multiplying by D^P would be unjustified and is not used.

## 3. Uniform total work for arbitrarily unbalanced class sizes

For each macro pair group its Γ sheets by the class χ. Set

    b* = u−ell−floor(L/10).

Within each class split into batches of 2^b* columns, padding the last if needed. Over all classes the padded number of columns is ≤Γ+P 2^b*, so the relative padding is at most 2^(−.095L+O(1)); this includes singleton classes and does not require class counts to be divisible by 2^b*. A padded column has all data zero. Do not execute any paired product on a padded column, although the fixed linear decoder can include it. Within each genuine sheet actual right-sheet addresses are still τ(γ), so physical pair ownership is unchanged.

The outer logarithm sum for the main bank transform is now n+b*=2L+u−floor(L/10). The logarithmic loss bound is ≤(2.05)² L/21.9+O(1)<.191895L+O(1), strictly below the same .195037L deficit. Shared loss ≤(.09)² L/21.9+O(1)<.000370L+O(1) against .005L, and pregate margin is much larger. Thus the original compact-aspect O(E) work bound survives. The output formula still takes one private product per good actual edge, and the same small fraction of bank/shared/naive products per actual sheet; the relative product overhead does not include padded columns. Explicit fixed coefficients can be generated per macro pair and used class in poly(L)2^{8L} work as in the original proof; there is at most one such setup per nonempty class before a batch of 2^{(22−.1)L−O(1)} padded outputs. One can store the palette in O(PQ²D)=O(E) words because P≤Γ. Reading and bucketing an explicit arbitrary χ uses (Q/B)²Γ≤E words and O(E) operations via indexed lists; no oracle or low-description assumption is required. The same presentation and central-constant distinctions from the earlier all-ring/integer claims apply. In the packed version arbitrary noncontiguous sheet groups can obstruct the contiguous packed output layout; **this addendum does not claim packed output-optimal time for arbitrary χ**.

Relation to previous work: this is stronger than repeating one pattern per macro pair, and does not rely on every class being heavy. Different earlier affine palette notes established upper work only and compared via the C4-free model; they did not give a simultaneous near-classical Ω(Ew) barrier after arbitrary adversarial palette assignments. Dense selector and arbitrary-cover/tag saturation are still inherited, and not claimed as discoveries. The e* handling matters independently of the wider width and would apply to other quotient ensembles whose permutations and one designated common edge have these laws.
