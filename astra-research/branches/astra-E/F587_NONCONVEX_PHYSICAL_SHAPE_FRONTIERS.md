# F587. Physical shape-exponent frontiers can be arbitrarily nonconvex

A falsification result for attempted convexification of F574. Even acyclic choice among ordinary exact recursive MM phases can have as many strict separated minima along one fixed-volume shape segment as desired. If the two elementary orientations can instead be freely mixed deeper in the tree, the midpoint estimate changes strictly. It is an exact comparison of declared palettes, not an unrestricted matrix multiplication speedup.

## 1. Two base exact templates

Use rank 11 for shape <3,2,2>: split the 3-row axis into 2+1; the 2×2×2 subproblem uses Strassen rank 7 and the remaining <1,2,2> uses 4 classical products. Its cyclic orientation <2,2,3> is equally exact. The certificates are integral as inherited from Strassen. Let

    d_A=(log 3, log 2, log 2),  d_B=(log 2, log 2, log 3),
    s=log 12,  gamma=log(12/11)>0.

Each elementary stencil has 11 paid children with exactly the same shape ratios (bounded uniform padding). For a pure phase of any such template with side displacements d, volume factor H, and R<H slots, exact exponent is

    U_d(x)=S(x)−log(H/R)*min_i (x_i/d_i).

Indeed continued recursion uses identical child dimensions, so stopping at depth tL costs exponent S−t[log H−log R], beneficial until first thin face. Bounded padding is harmless: repeated ceilings of positive contractions shift pure size sequences by O(1), so the maximum profitable legal depth is L min_i x_i/d_i+O(1) whenever all coordinates scale positively. With a fixed tiny cutoff choose it large enough for safe contraction; floor values then follow by continuity or the face squeeze. Equivalently prove lower by replacing every leaf by the original-volume lower bound divided by H^(depth), and upper by uniform recursion to fixed thin face. Classical optional stop does not improve the exponent because depth adds only negative change per step. Shape x is the natural logarithmic normalization; no rounded finite-size gains are used.

## 2. Arbitrarily many strict wells

Fix an integer m≥1. For 0≤k≤m use the Kronecker composition of k copies of elementary A and m−k of B as one pure stenciled phase. It has displacement

    d_k=k d_A+(m−k)d_B,   H=12^m,     R=11^m.

Root phase may dispatch via one constant classical partition to all children in any one chosen phase k, and optionally stop classically. Subphases cannot dispatch to one another; they may only repeat their k-stencil or stop. Thus root exponent is min_k U_{d_k}(x), preserving the phase-lock. Analyze the line segment x(t)=(1−t)d_B+t d_A with t∈[0,1], which has exactly S(x(t))=s. At t=k/m, x=d_k/m and savings m gamma min(x_i/d_{k,i})=gamma. At any other t on the segment, every d_j/m has the same coordinate sum as x and differs from it, hence has at least one coordinate strictly larger than x. Its minimum ratio is strictly below 1/m, so the saving is strictly below gamma. The root profile therefore equals log 11 at exactly the m+1 knot points and is strictly larger between them. Each knot is a strict local minimum; no convex profile on that segment can agree with two adjacent minima and have a strict higher midpoint. This is a physical family over Q (and any field for the integer identity); phase labels specify fixed allowed pure stencils.

## 3. Convexification corresponds to a real but different palette

If root and every recursive node instead may freely choose either elementary template individually, then every point on the shape segment attains exponent log 11: choose k≈tL stages of A and L−k of B, with O(1) adjustment for face/padding, and evaluate final constant-size products. For an explicit lower bound in this *unified* palette set a=log(11)/log(12). Each applied template has 11 children, each child's physical volume >= parent volume /12 when padding upwards. Thus induction using classical leaf cost≥volume^a gives lower cost≥volume^a, yielding log 11 on the fixed-volume segment. The strict improvement of the unified available catalogue over pure locked choices in between the knots is therefore proved on both sides, not just pressure simulation. This is not a claim that allowing unrestricted free switching is always possible for phase-constrained algorithms (e.g. phases may represent different supported tensors). Nor does it compete with known free MM schemes.

At m=1 and midpoint the locked phase exponent is

    log 12 − log(12/11) * [ (log 6)/(2 log 3) ]

while the freely mixed catalogue is log 11. Both templates are real outer exact algorithms, not fake padded groups. Holding phase fixed throughout recursion misses the gap; convexifying its shape-price profile creates a different computation.

## Reproduction

F587_verify_nonconvex_templates.py checks all 288 Brent coefficients of the two rank-11 oriented stencils; evaluates the exact integer costs at matched rays and the even-d midpoint for locked phases; and verifies strict intermediate gaps in the analytic 8-phase profile. Logs in those displays are numerical for convenience; strictness follows from equal coordinate sums and positive gamma as above.
