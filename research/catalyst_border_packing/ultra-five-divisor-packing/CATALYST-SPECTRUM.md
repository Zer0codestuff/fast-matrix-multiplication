# Which mixed-aspect obstructions survive every catalyst?

For an ordinary rectangular packet `MM(a,b,c)`, its **weighted aspect** is the point b/c with weight a c. Add across independent packets. Write μ_S and μ_T for these finite positive measures for S and T. Suppose the two outside dimensions match, so the measures have equal total mass and equal first moment.

This note proves three things:

1. All convex power moments of these shape measures are monotone under **arbitrary border catalysis**, without common aspects. For geometric aspect supports, these moment conditions, including endpoint derivatives, exactly determine when a catalyst can clear the **entire profile obstruction**.
2. There is a compact example genuinely using different aspects. The uncatalyzed conversion fails even on the border, yet an exact ordinary catalyst of outside dimensions (2,3) works. Its total outside dimension **5 is minimal** even against arbitrary border catalysts.
3. Two arbitrary matrix-product sums cannot be catalytically equivalent in both directions unless their entire packet multisets already agree.

The geometric profile criterion alone does **not** characterize exact transport; the example supplies a separate integer witness.

## The shape measure and an arbitrary catalyst

For a concise catalyst C having canonical slope quotient dimensions `u_h,v_h`, its convex canonical profile is

    F_C(t) = sum_h u_h (t−v_h/u_h)_+.

This follows from the one-sided slopes of the maximizing pair function: at a breakpoint the domain dimension increases by u_h. Give C its own aspect measure μ_C, with point u_h/v_h and weight v_h for each layer. Then the profile of S⊗C at t is the sum, over pairs of points r,s from μ_S,μ_C, of their product weights times `(t r s−1)_+`. Thus the necessary border profile inequality is exactly

    μ_S * μ_C  ≤cx  μ_T * μ_C,

where * multiplies independent points and their weights, and ≤cx means smaller for every convex function. Necessity follows by transporting any full-source maximizing pair to the target, as in [CATALYST-CANCEL.md](CATALYST-CANCEL.md). The hinge tests exhaust convex order because the two measures have equal mass and mean. Conversely every rational positive finite aspect measure, up to a common weight scale, is realizable by an ordinary matrix-product sum: choose integer widths giving each ratio, then scale all weights to divisible integer row multiplicities.

For example, for p<0 or p>1 one gets

    sum_i a_i b_i^p c_i^(1−p) ≤ sum_j u_j v_j^p w_j^(1−p);

for 0<p<1 the sign reverses. Each moment of the product measure factorizes and the positive catalyst factor cancels. Convex x log x and −log x give endpoint tests (the catalyst correction cancels since the masses and first moments agree). If the base measures differ, these inequalities are all strict: multiplying by a finite positive measure cannot make two distinct finite positive aspect measures equal, as their difference has a largest nonzero support point, and the largest support point of the catalyst produces a nonzero product at the highest possible point. Strict convexity with equal mass and mean then gives strict inequality.

## If all aspect points are on a geometric grid

Let q>1 be rational and all base aspects be integer powers of q. Let d_i be the signed weight of q^i in μ_T−μ_S. Define the finite Laurent polynomials

    D(x) = sum_i d_i x^i,
    G(x) = sum_k g_k x^k,      g_k = sum_i d_i (q^i−q^k)_+.

Finiteness of G uses equality of mass and first moment. Taking two consecutive differences of the hinge values gives

    D(q x) = ((x−1)(q x−1)/((q−1)x)) G(x).

Thus `G(x)>0` for every x>0 is exactly the strict moment/endpoint condition above (unless the two measures are equal, when G vanishes identically). If a catalyst measure is supported at q^j with weights c_j, its hinge values on the same grid are the Laurent coefficients of `G(x) K(x)`, where `K(x)=sum_j c_j q^j x^j`.

Consequently **there exists a finite catalyst clearing every convex profile inequality if and only if G≡0 or G is strictly positive on all x>0**. Necessity even for nongrid arbitrary catalysts was proved by moments. To see sufficiency, shift G by a power of x, so its first and last coefficients are nonzero. Positivity on x>0 makes both those coefficients positive. Homogenize it to a polynomial strictly positive on the compact segment x+y=1, x,y≥0. Multiplying by (x+y)^N eventually makes every homogeneous coefficient positive: after division by the corresponding binomial coefficient, its k-th coefficient converges uniformly to the homogeneous polynomial at (k/(N+d),1−k/(N+d)), where d is the degree. This convergence follows term by term from the ratio of binomial coefficients, which equals `(k)_i (N+d−k)_(d−i)/(N+d)_d` for the coefficient of x^i y^(d−i); fixed-degree falling factorial products approximate the corresponding normalized powers uniformly with error O(1/N). The limiting minimum is positive. Specialize y=1 to get K=(1+x)^N and convert its positive rational weights `c_j=K_j/q^j` into ordinary catalyst packets. Every breakpoint for the product profile is on the same grid, so coefficient positivity clears the entire profile. This argument proves only a profile feasibility statement, not integer transport or scalar complexity.

## Small exact separation with an optimal catalyst

Take

    S = MM(1,16,16) ⊕ MM(1,20,5),
    T = MM(4,1,2) ⊕ MM(12,2,1) ⊕ MM(1,8,1).

Both outside dimensions are (36,21). The source has 356 middle variables and the target has 12. Their signed aspect weights on 1/2,1,2,4,8 are 8,−16,12,−5,1. Their hinge differences on these same points are 0,4,−4,4,0. Thus the original S cannot even border-restrict to T, although all variable dimensions fit.

Now tensor both with `C=MM(1,1,1) ⊕ MM(1,1,2)`. Its outside dimensions are (2,3). With lexicographic order (original packet, catalyst packet), a complete exact transport matrix is

    [[0,0, 0,8,0,0],
     [4,4, 0,4,0,0],
     [0,0, 2,0,1,1],
     [0,0,10,0,0,0]].

Check each of the two width equations and the multiplicity equation. Ordinary coordinate blocks then realize the conversion. The replay compares all 120 separately labelled ordered trace terms with the literal tensor product, including absence of extra terms.

To prove optimality against **arbitrary** border catalysts, inspect their canonical aspect layers. A single distinct slope only rescales the negative hinge, so at least two different positive layers are necessary. With total outside dimension ≤4, at most two nonzero layers fit, each then necessarily (1,1): no variation is possible. At total 5, outside dimensions (3,2) allow distinct layer sizes only (1,1),(2,1). Their geometric multiplier is 1+2x, and `(1−x+x²)(1+2x)` has negative coefficient at x². Hence (2,3) is the only possible ordered outside pair at the minimum total dimension, attained by the exact matrix catalyst above. This is a fixed-resource catalysis result, not a scalar-product saving.

## Cancellation of two-way catalytic equivalence

If S catalytically border-restricts to T and T to S, their all-power moments and mass agree, so the two weighted aspect measures agree. For finite measures the largest differing atom dominates at sufficiently large p, proving this without any uniqueness theorem. By [mixed-aspect replacement](CATALYST-ASPECTS.md) each direction has an exact ordinary matrix-product-sum catalyst. Tensor the two catalysts together to get one and the same ordinary D. Concision of the exact maps in both directions makes even the third dimensions equal.

Apply [the full transport rule](FULL-TRANSPORT.md) to S⊗D and T⊗D. When all three variable dimensions are saturated, it forces the packet multisets to agree: the inequality from `sum_i b_i c_i = sum_i (sum_j e_ij v_j)(sum_j e_ij w_j) ≥ sum_j v_j w_j` is an equality only if each row and column has exactly one entry equal to one, with everything else zero. Every summand is positive, so unmatched rows or columns are impossible. Finally cancel the common multiset D from the tensor product: encode each packet's three integer sizes as a monomial in separate prime-exponent variables for the three coordinates. Direct sum is addition and tensor product is multiplication in an ordinary polynomial ring over the integers, an integral domain. Hence S and T had identical packet multisets all along.

Replay: `python3 -B catalyst_spectrum.py | cmp - catalyst_spectrum.json` and `shasum -a 256 -c CATALYST-SPECTRUM.sha256`. The independent checks include exact rational hinges, all candidate slope profiles of total size at most five, literal ordered coefficients of the activated conversion, and finite positive-polynomial multiplication examples.
