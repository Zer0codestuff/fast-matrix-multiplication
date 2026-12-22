# A fixed one-depth regrouping rounds every non-midpoint mean phase, with no extra arithmetic

For the positive stored iid model at dyadic width w, precision H=2^(p−1), H→∞, H/√w→0 and no exponent clipping, let the exact product mean satisfy μ_H→9/4 and let a=lim (μ_H−9/4)H/2. For every fixed a∉Z+1/2, a **single data-oblivious binary addition tree** (known from w,p alone, not told a) outputs the correctly rounded exact stored dot with probability→1. Exactly w rounded products, w−1 ordinary nearest-even additions, and one reported p-word. Maximum addition depth log₂w+1 is minimum for a tree that works throughout these phases. The tree moves only O(w/H) input lanes and changes O((w/H)log H) old internal dependencies. The preceding phase-blind construction (f529ffdf…) duplicated sparse portions of two full-width mains; none of that duplication or the second additional depth is needed.

This is a distributional, pure-tree guarantee. The exact family includes original full-binade uniform factors (a=−3/4) and all the fixed phase perturbations from PURE-PAIRWISE-RNE-SPARSE-PERIODIC-REGROUPING.md §3 (f007a5e4…), obtained by an O(1/H) replacement mixture on one factor. The same proof holds more generally whenever the physical flat-binade entrance properties verified there hold. It does not assert that fixed-precision trees are correct for arbitrary inputs or uniformly near a limiting half-integer phase.

## 1. Two shifts, applied to disjoint halves

Let Δ=2w/H, the root grid, and N_H=9H/8 even (for H large). Divide the w lanes into **disjoint** halves of w/2. Each half has local ulp Δ/2 and the same exact mean phase a relative to the same nominal count N_H; it is still subcritical because H/√(w/2)→0. Set C=2^floor((log₂ H)/2), K=CH, q₁=nearest integer to 4C/9, q₂=nearest integer to 4C/3. In half i mark q_i lanes per K-period, spaced at positions floor(j K/q_i), 0≤j<q_i. The asymptotic removed mass in the half's local ulps is

    ρ_i = lim q_i μ_H/(2C) = 1/2 or 3/2.

Here K=O(H^{3/2})=o(H²), and each subinterval of m slots misses O(m/H+1) active products. Delete those slots from the main shape by contracting the zero-child vertices of its balanced tree. Put the removed terms into that half's side tree (balanced per period, then balanced across periods). Let M₁,M₂ be the two computed mains and S₁,S₂ the two computed sides. Output the literal three joins

    RN( RN(M₁+M₂) + RN(S₁+S₂) ).

Each of the four subtrees uses a disjoint input index set. If all operations were performed exactly its output is exactly the original dot, with no proportional mean correction, shifts numerically added to operands, externally randomized arithmetic, or omitted formal terms. Product evaluation unchanged.

## 2. Arithmetic gate count and matched comparator

All leaves of this tree are distinct and every slot is used once. Within any subtree contracting zero leaves and unary vertices leaves exactly (actual leaves)−1 additions. The four subtrees plus the three joins therefore perform exactly w−1 additions. The two mains of nominal shape w/2 have depth ≤log₂w−1. Each side depth is log₂(w/(2K))+ceil(log₂ q_i)≤log₂w−1. After its join and the final join the bound is log₂w+1. This counts only real executed additions; the mathematical zero-padded layout does not consume any addition or product gates.

At each old level with subtree width m, at most min(w/m,O(w/H)) existing nodes have a descendant removed. Summing below m≈H and then geometrically above it bounds changed old nodes by O((w/H)log H). The side contains O(w/H) nodes and the three joins cost O(1). No baseline tree is actually executed twice. Arithmetic comparisons or runtime adaptation are not needed. The layout depends only on p and w.

A depth-log₂w binary addition tree with exactly w distinct leaves and ordinary binary gates must be complete balanced. All leaf permutations have the same scalar law on iid products. The original population with a=−3/4 is a case on which its balanced attractor is wrong, so no depth-log₂w tree is uniformly successful on the class. This comparison does not conflate an arbitrary accurate blocked scheme (additional residue operations or more depth) with these exact addition-count and pure-tree constraints.

## 3. Physical phase and side restoration

The periodic-hole entrance proof in f007a5e4… §1 extends exactly as in the two-template predecessor f529ffdf… §2, because the three uniform inputs are unchanged: (i) every large anchor has at least B/2 raw active lanes and regular mean binade, (ii) at fixed small size m inside a large ancestor B the touched fraction is O(m/H+m/B)=o(1), so the small-level bias estimate holds, (iii) for a fixed frontier depth in an H²-sized critical root, all children are much larger than K and have **identical** aligned hole patterns within the chosen half. Their exact active mean shifts by q_i μ_H/(2C), and their variance factor 1−q_i/K→1; high-digit smoothing and absolute W1 enter with precisely those macros. The halves can be handled independently, using the original same-operand convention, not a fictional joint error model. The macro band and stable even exit are the physical theorem: no inference solely from expectation.

Thus with probability→1 the main counts in their own half units are the two even integers

    k₁ = e₂(a−1/2),      k₂ = e₂(a−3/2),

where e₂(x)=2 floor((x+1)/2) away from odd x. Neither shifted argument is odd by hypothesis on a. The values of M_i on this event are (N_H+k_i)(Δ/2). Their sum is **exactly representable in the global binade**: N_H+(k₁+k₂)/2 is an integer, and near N_H. We take an actual ordinary binary addition, not an exact linear map assumption.

S₁/Δ→1/4 and S₂/Δ→3/4 in L². The side argument applies literally from f529ffdf… §3: each period has q_i≈√H iid active words, the local group depth is O(log H), the period totals are independent. If the number of periods is ≤O(H³), the positive O(log H/H) relative error and bounded sample variance suffice. Beyond that, take one fixed initial block of ≍H³ period totals, with normalized group sum very close to μ_H q_i in all but exponentially small probability. Sandwich its law between clamped RNE words max(X,U), min(X,L) to two even stored references within any fixed small relative ε of μ_H q_i but away from binade edges. At that stage both clamp defect radii tend to zero; then use the even basin and monotonicity on all arbitrarily many further dyadic levels. The outer spacing is at most twice the reference spacing since physical side group averages are ≤(4+o(1))q_i and both references are near 2.25q_i. Finally divide the group averages by q_i and send ε→0. This reasoning does not use a bounded log w/H when w is allowed enormous. The rounded S₁+S₂ differs from the real side sum by o(Δ), since its scale is O(Δ) and its rounding precision is p.

Combining, the phase entering the final addition's quantizer tends to

    (k₁+k₂)/2 + 1
      = floor((a+1/2)/2)+floor((a−1/2)/2)+1
      = floor(a+1/2).

The identity follows by setting u=a+1/2 and separating parity of floor u. The limit is a valid grid word with half an ulp to either midpoint. The true stored dot has normalized phase a+o_P(1), because its normalized fluctuation is O(H/√w), and so its own correctly rounded word tends to the same integer. L² error converges to the terminal constant (floor(a+1/2)−a) in upper root units: main branch errors about their even words vanish in L² by the stable basin, and the same holds for the tiny side perturbations. Thus probability correctness is not obtained by comparing two unrelated random simulations.

## 4. Novelty/scope control

This is a **pure reshape of the binary reduction** with exact gate counts. Prior same-precision correctly-rounded summation with error-free residuals or multiword accumulators is not at issue; nor is any claim that balanced blocking or reordering was previously unknown. Compared to the earlier 3+1 phase-specific result, the proof gives a tree chosen without the precise mean phase and moves O(1/H) of inputs. Compared to the earlier two full-width phase-blind sparse paths, there are no repeated main additions and the worst depth overhead is one, not two. This is separate from the supercritical antithetic covariance result, where simpler compensated blocked controls can already beat the proposed estimator.
