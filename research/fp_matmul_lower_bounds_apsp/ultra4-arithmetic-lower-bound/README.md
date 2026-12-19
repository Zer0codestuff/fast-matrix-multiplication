# A multiplication lower bound for fully rounded arithmetic circuits
     
Under a local error criterion, even a rounded circuit that uses nonlinear preprocessing, mixed linear forms, or arbitrary fused multiply-add cannot hide the classical multiplication count. The guarantee in question measures error in output (i,k) against its own input row and column:
     
    local_error(i,k) =
        |computed(i,k) - (AB)(i,k)| / (max_j |A_ij| max_j |B_jk|).
     
The theorem concerns arbitrary nonzero row/column scales, not normwise errors on balanced matrices.

**Single circuit.** Fix any fully rounded straight-line arithmetic circuit with dyadic constants. If it uses fewer than mnp data-data multiplications to compute an m×n times n×p matrix product, then its worst local error has limit inferior at least **one** as the least participating binary precision tends to infinity. More precisely, for every η<1 and all sufficiently high precisions, arbitrarily mixed across gates, there is a dyadic input with positive row and column norms exhibiting local error >η. Exponents are ideal and unbounded. The same holds with a different criterion such as the smaller classical entrywise absolute-product scale (|A||B|)_{ik}, wherever its denominator is nonzero.

**A finite adaptive portfolio.** If the output is adaptively chosen from L fixed circuits, each with fewer than mnp products, there is one dyadic input on which every candidate has some local error exceeding any prescribed ε<1/(4 n L²), for all sufficiently high minimum precision. This is a lower bound uniform in the circuit coefficients and the rule used to select the circuit. It rules out a local O(u) guarantee from a fixed finite set of such computational paths, not from data-dependent exponent operations or an unbounded portfolio.

These are floating-point operation lower bounds under the stated accuracy criterion, not new lower bounds on ordinary algebraic rank.

## Model

A stored gate is a correctly rounded fixed dyadic linear combination of earlier stored values, a correctly rounded scalar multiplication, or a correctly rounded fused product plus a fixed dyadic linear combination of earlier values. Dyadic constants, signs, copies and exact multiplication by a fixed power of two are allowed. A product between two data-dependent operands costs one multiplication, including when fused. A product with a known constant can be absorbed into linear processing. An operand is not a known constant merely because its formal expression becomes constant only after algebraic cancellations in earlier, rounded gates. The circuit can contain products of values that already depend nonlinearly on both inputs; no bilinear shape, unrounded correctness or significant-digit model for individual input coordinates is presumed. Gates may all have different precisions. Each participating precision is high enough to represent the selected dyadic coordinate significands. Nearest-even binary rounding at every genuine arithmetic gate, with unbounded exponents, is assumed.

This includes fixed-size compensated arithmetic or multiword expansions implemented by the same rounded scalar operations; each component is a separate stored register. The theorem also allows a final exact linear combination of stored registers, provided no such unsplit affine expression feeds a further multiplication. It does not cover data-dependent scaling or division, exponent inspection, square root, variable shifts, arbitrary exact pre-encoders, or unbounded iteration.

## 1. Separate every row and column by its own scale

Let t=2^−h. Multiply each directional input row x_i by t^{a_i}, and each directional input column y_k by t^{b_k}. With zero-based indices, choose
     
    K = 2mp,
    a_i = K + 2i,
    b_k = K + 2mk + 1.
     
The directions x_i,y_k are independent variables in R^n. Constants have weight zero. This uses only O(mp) distinct integer scale slots, independently of the degree or size of the circuit.
     
Associate each register to either the exact zero polynomial or a single monomial in t with a coefficient polynomial in the directional variables. Compute this assignment formally, before choosing directions or a floating-point precision:

- A stored input already has its assigned power, with coefficient its directional variable.
- Multiplication adds powers and multiplies coefficient polynomials.
- For a stored linear gate, collect arguments of the same exponent. Retain the smallest exponent whose coefficient polynomial is not identically zero; a zero group drops out. A fused gate includes its raw product among these arguments before applying the same rule.

Any fixed circuit has only finitely many nonzero coefficient polynomials, including the groups considered before rounding. Choose directions outside the zero sets of these polynomials. For any chosen dyadic directions, every coefficient and grouped coefficient value is dyadic. Thus at sufficiently high precision all selected leading coefficients are exactly representable. For sufficiently small t, the higher powers of t are less than half the distance from the leading value to the nearest distinct representable number; rounding keeps exactly the leading coefficient times its own power of t. This holds inductively, including cancellation of an identically zero group in a fused expression. All quantities are normal in the ideal exponent model. For arbitrarily prescribed precisions above the threshold, h may depend on the greatest precision. The proof does not interchange a precision limit and a fixed-exponent limit.

Each surviving coefficient is homogeneous in this weighted grading. All degree-one weights are distinct and in [K,2K−1], so any polynomial of weight a_i or b_k is linear in its own group only. All target weights a_i+b_k are distinct odd integers between 2K+1 and 3K−1. A pure row-row or column-column quadratic has even weight, and a monomial of degree at least three has weight at least 3K. Thus a coefficient of weight a_i+b_k is bilinear in exactly x_i,y_k and independent of all other groups. There is no need to separate scale weights for every high-degree monomial. Degree-zero coefficients are fixed constants.

## 2. Split the real multiplication cost by output scale

The correct entry is t^{a_i+b_k} (x_i·y_k). Consider a register or final linear output contribution with the matching exponent. It can only be a linear combination of weight-matching bilinear terms created by earlier multiplication gates. A multiplication can create a *new* such term using operand weights a_i,b_k, and contributes at most one rank-one bilinear form. Any other possible split at this weight has weights 0 and a_i+b_k, and only scales a previous bilinear form. There is no negative-weight factor. The same reasoning applies to the raw product at a fused gate.

Each product gate is charged for at most one pair (i,k), since the weights a_i+b_k are distinct and the argument weights at a gate are fixed before substituting the directions. Let k_ik be the number of multiplication gates charged to that pair. The coefficient at that output's required weight, if present, is a bilinear form x_i^T S_ik y_k with rank(S_ik)≤k_ik. Any leading output weight below the required weight yields asymptotically divergent normalized error on generic directions; one above it has effective coefficient zero. With fewer than mnp products, at least one pair has k_ik<n.

At that pair, if there is no lower output weight, choose Y in the nonzero kernel of S_ik with max norm one (including the case S_ik=0); choose X to be a basis vector selecting a largest-magnitude entry of Y. Then the computed coefficient is zero while the exact entry has coefficient ±1 and the local scale is one. The kernel point need not itself be generic. By continuity of the bilinear coefficients, nearby generic dyadic directions have local coefficient error arbitrarily close to one; use a fixed such direction for each η<1. The actual asymptotic circuit result for this fixed input direction then gives error >η for sufficiently high precision and sufficiently small t. If any output has a lower exponent, a generic witness already gives divergence. One may perturb X,Y so that the classical absolute-product denominator is positive; it is at most the ordinary local scale times n and coincides with the positive local scale at the kernel witness.

## 3. Quantitative bound against a finite adaptive portfolio

Give each of the L paths its own deficient output and difference matrix D=S−I; set S=0 when the matching coefficient is absent. A path with a lower output exponent already diverges on any common generic directions, so ignore it in this step. For each deficient path, choose Y in the kernel of S with max norm one and X a corresponding basis vector as above. Therefore at least one entry of D has magnitude ≥1/n: otherwise its row sum in absolute value would be less than one.

Choose every coordinate of every direction independently and uniformly on [−1,1]. For fixed D with |D_ab|≥1/n, after conditioning on all components of y except y_b, the chance that |(D y)_a|≤δ is at most nδ. On its complement, conditioning on y and all components of x except x_a, the chance that |x^T D y|≤ε is at most ε/δ. Taking δ=sqrt(ε/n) bounds the total probability by 2 sqrt(n ε). With ε<1/(4 n L²), the union of the L excluded events has probability <1. Delete the measure-zero algebraic exceptional sets for all programs, and choose a dyadic point in the remaining open set with every row and column direction nonzero. Its max norms are at most one, so absolute coefficient error >ε gives local error >ε. A path with larger leading output exponent may contribute a vanishing tail; strict inequality gives enough margin for a single small t to work for the whole finite portfolio. This proof allows any selection rule, even one that can see the exact input.

## What this improves

The preceding [local-accuracy packet](../ultra4-local-accuracy) used one suppressed row and column, classified the products of a fixed bilinear decomposition, and got a sharp exact unit witness plus finite IEEE examples. Here *all* row/column scales coexist in one input; every rounding register carries only one scale once the scales separate. This proves an operation lower bound for general fully rounded nonlinear arithmetic and finite algorithm switching. The asymptotic separation construction does not by itself certify a finite exponent range or a practical crossover. The finite normal-range fixture below illustrates one nonlinear algorithm separately.

A direct data-dependent power-of-two normalization of every row and every column is an escape, not a contradiction. It cannot be encoded as any fixed finite portfolio with fixed coefficients over unbounded exponents. Under finite physical exponent ranges, it may be implementable by a large menu or exponent operations, both outside the obstruction.

## Exact and native replays

Run `sh replay_all.sh`. The symbolic compiler verifies each ordinary product coefficient before removing lower-priority scales. An independent signed-dyadic evaluator then checks **15,820 register values** at the complete circuit level, using both the compact linear-width exponents above and an independent base-power choice, each under two precision assignment modes, across ordinary multiplication, FMA dot products, four Strassen phases, 48-product Winograd with and without FMA, and a 51-product Winograd variant with degree-three products and exact algebraic cancellation at an FMA. Both classical fixtures have full rank at every required scale. Each sub-classical circuit has a missing or rank-deficient target scale. The included common real-precision-model dyadic input gives a maximum local scaled error greater than **1.39924** whichever of the four seven-product Strassen phases is selected; this particular common input is not asserted to fit finite hardware exponent bounds.

A separate finite IEEE example demonstrates why nonlinear mixing is material to the theorem. For a 4×4 product, Winograd's inner-product identity uses

    (a0+b1)(a1+b0) − a0*a1 − b0*b1

for two paired inner coordinates. Its row-only and column-only corrections are shared. This costs 48 products versus classical 64. In binary16 set every A entry to 32 and every B entry to 2^−7. Each mixed addition rounds to 32, so each paired result is 0−2^−14. Every returned entry is **−2^−13**, while every correct result is **+1**, with no underflow/overflow or invalid operation. Per-entry local scaled error is 4+2^−11. The native arm64 and exact integer checks agree. The identity itself is older; this fixture checks the stated issue, not a new Winograd algorithm. Neither these examples nor the main theorem imply measured normwise instability on balanced inputs.

### A normal-range adaptive Strassen counterexample

A single actual binary16 input also defeats the four row/column phases **and every permutation and parenthesization of their signed output sums** after the seven leaf products are rounded:
     
    A = [[-32, -32],  B = [[-32, -2^-7],
         [-2^-7, -2^-7]]  [-32, -2^-7]]
     
    exact AB = [[2048, 1/2],
                [1/2, 2^-13]]
     
With neither phase flipped or both flipped, the bottom-right result can only be −1/2 or 0, instead of +2^−13. With exactly one phase flipped, the top-right result always computes to zero instead of +1/2. Every path has a local scaled error at least **2**, since both correct failing dot products consist of two equal positive terms. This is a fixed finite example for this four-phase portfolio, not an all-portfolio IEEE exponent theorem. The exact dyadic replay exhausts the addition trees and checks every nonzero pre-round and stored operation is normal. The independent native binary16 replay confirms both sets of possibilities and no exponent or invalid exception.

## Exact block-local operation count

Partition the output rows into groups of sizes r_1,…,r_s and the output columns into groups of sizes c_1,…,c_q. Scale one entire A row group by its own power of t and one entire B column group by its own power of t; use the compact weight formula with s,q in place of m,p. Require that each output coefficient approach the correct one uniformly, after division by the product of those two input blocks' max norms. In this fixed dyadic circuit model the **optimal multiplication count** for such an O(u) guarantee is

    Σ_(i,k) R_dyadic(〈r_i,n,c_k〉),

where R_dyadic denotes the minimal number of rank-one terms in an exact ordinary bilinear decomposition with dyadic coefficients.

For the lower bound, a target scale now carries the coefficient *tensor* of its whole rectangular output block, rather than one scalar bilinear form. A charged multiplication contributes one rank-one term to that tensor, with an output vector obtained by propagating its coefficient through linear combinations and weight-zero factors. All these coefficients are dyadic. Charged gate sets are still disjoint across pairs. If a target tensor is not exact, use a generic dyadic directional input where an entry's coefficient differs; that gives a fixed positive scaled error at high precision (a lower-weight output instead diverges). Hence every block pair requires at least its full dyadic rank. The same necessity applies to the most costly path in a fixed finite portfolio: if every candidate uses fewer than the stated sum, choose one nonzero error polynomial per deficient candidate and avoid all their zero sets on one common input. The polynomial lower-bound method here does not give a rank-independent quantitative error floor for arbitrary block tensors.

For sufficiency, independently run optimal exact dyadic bilinear algorithms for the individual block products. For each fixed finite algorithm, the usual absolute error propagation through linear gates and a single product layer gives max-entry error at most a constant times u times the two block max norms; no growth across uncomputed blocks enters that bound. The algorithms use exactly the stated sum. No new claim about the unrestricted dyadic rank of any nontrivial block is needed for this characterization.

In particular, singleton **rows alone** already force mnp products even if B is measured by its *global* max norm; no column equilibration is assumed in this lower-bound metric. For a 1×n times n×p block, flatten along the B mode: its np columns form an identity, so its dyadic rank is exactly np. Moreover, a single circuit with fewer than mnp products has a row charged fewer than np products. Fix B of max norm one in the common kernel of the charged B forms and choose the A row basis vector selecting a largest-magnitude B entry. This gives the same liminf near-unit bound just by taking nearby generic dyadic directions, now with no separate B-column scale in the denominator. The column-only statement is symmetric. When both sides consist of a single group, the characterization instead gives ordinary dyadic rank, as expected from a normwise guarantee.
