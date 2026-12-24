# Universal quartic circuits via a skew-triple and matching source portfolio

**Independently reviewed theorem.** For every fixed field, conditional on the explicit recent spectral and exact-rank primary inputs below, we prove
\[
 \boxed{\gamma_4(\mathbb F)\le 500/351=1.4245014245\ldots.}
\]
This strengthens the supporting bound 1.4696938 in FORMAT.md, and improves the prior public 1.799 (2105c9d). It closes 65.2% of the known interval from 1.799 to the lower \(\sqrt{3/2}=1.22474\ldots\) (Alderliefste Dec17, §5 pp17–19, [2612.03187v1](https://hexagonmath.org/2612.03187v1)). This is the exponent of unrestricted division-free scalar circuits for grouped powers of arbitrary fixed fourth-order coefficient tensors with side at most \(n\), not separated rank, the unit tetrahedral graph exponent, or the ordinary square matrix multiplication exponent. No hardware performance claim. The all-order sharp graph capacity comparison in FORMAT.md is complementary, not needed here.

## 0. Primary gate and exact dependencies

Fresh Dec24 primary searches across arXiv, GitHub, Hexagon and aiXiv: exact phrase universal quartic circuit exponent, graph/arbitrary tensor format and skew trilinear products, spectral geometric median, cube/tetra contraction. Most recent matched upper prior remains our earlier 1.799 (the public 2105c9d, conditional); latest Zhou [2611.38525v3](https://arxiv.org/html/2611.38525v3) §6.2/Table has 2−23/240000 via Wang et al. We use its Theorems 3.15/3.23 (complete CAT(0) spectral geometry, exact general-format median capacities), Theorem 2.15 (Strassen spectral comparison), Prop2.21 and Lemmas2.18–2.19 (asymptotic circuit restriction on concise tensors, power rule, recovery of fixed local maps). No invalid circuit subadditivity or submultiplicativity is assumed.

New essential input: Liu, Dec22 [Hexagon 2612.05939v1](https://hexagonmath.org/2612.05939v1), *The universal asymptotic rank exponent in every order*, Thm6 and Cor7 including proof: balanced Euclidean vectors for four stationary directions; the proof explicitly says every weighted median cost on a chosen set does not increase in its Euclidean comparison. Apply with all four indices as the chosen set. Use the geometric part of Thm6 (complete CAT(0) tangent cones) only; ordinary CAT(0) point-glued short segments handle zero radii. Use [Alman–Conner–Michałek–VVW 2612.05793v1](https://hexagonmath.org/2612.05793v1) Thm1.2 sharp trilinear asymptotic rank format. Use [Zhu–Ren–Liu 2612.31998v1](https://arxiv.org/html/2612.31998v1), Lemma2.3/App A.2–A.3 simultaneous two-transverse-cut integral crossing. All are named late-2026 preprint dependencies; we do not claim independent proofs of them. Fresh Grenfell [Hexagon 2612.03435v2](https://hexagonmath.org/2612.03435v2) shared label diversity (point gluing, tree minima, four-site boundary) not equal-scope circuit upper. Fresh graph contraction prior Zhou Thm6.7 and CCC2026 Brand et al. concerns large-order sublinear growth and non-submultiplicativity, not this source. Primary equal-scope comparison rechecked before curation.

## 1. A fixed portfolio of sources

Fix physical pair cuts A=12|34, B=13|24, C=14|23 and the corresponding perfect matchings (each cut keeps the two edges of its named matching intact). Constants:
\[
 a_0=79/100,\quad b_0=83/100,\quad l_0=96/125,\quad s=3/10,\quad t=2/5,\quad h=351/500,\qquad 2s+t=1 .
\]
At a common large logarithmic scale Q, use three matching tensors: A and B have both edge widths \(Q^{a_0}\), C has both \(Q^{b_0}\). A fourth SOURCE TYPE is a product of four arbitrary trilinear tensors, one on each triple of physical vertices (pad the omitted leg). Each such triple has two smaller logarithmic dimensions \(s l_0\log Q\) and a larger one \(t l_0\log Q\). The heavy leg is the SINGLETON in cut C when that cut is restricted to that triple (i.e. the vertex paired with the omitted site in matching C). Thus each physical vertex belongs to three triples, exactly once as heavy and twice as small, and the total local log dimension is \(l_0\log Q\). More than one fixed trilinear witness portfolio of this same type is allowed. No direct sum has to be submultiplicative: we explicitly evaluate its actual mixed words in §2.

Widths may be rounded down by coordinate padding and/or first choose rational-power bases. For constructing the finite witness alphabet see §4.

## 2. Circuit upper for EVERY mixed word

Consider a word in the finite source alphabet, with normalized frequency \(P\) of A/B matchings together, \(Q'\) of C, \(R\) of skew-triple products. Then \(P+Q'+R=1\). (The prime on \(Q'\) distinguishes this proportion from the base \(Q\).) Let \(a,b\) be the actual log widths of A,B so \(a+b=a_0P\); let \(c=b_0Q'\) and \(z=l_0 R\). The physical input size on each leg is at most exponent
\[
 L=a+b+c+z=a_0P+b_0Q'+l_0R.
\]

For any pair cut group its two original inputs on each side into a bilinear table with an external contraction index; dot the two tables. For a graph matching that is kept internally, the two equality wires are contracted within the separate pair tables. Other literal crossing wires are retained on both sides. For a skew triple product assign each of its four fixed trilinear coefficient factors to the side containing two of its three vertices. The lonely input leg is a crossing wire. Each pair table is then trilinear on two original inputs and the bundled external index, obtained by contracting all local aux indices with the fixed tensors. On cuts A and B each singleton is small, so the four crossing widths sum to \(4sz\); on cut C all singletons heavy, so sum \(4tz\). This is an exact coefficient-network rearrangement; no cost of explicitly constructing a dense local trilinear coefficient table is incurred.

Two alternatives, each literal.

* Cut C directly, without crossing deformation: outer log width \(D_C=2(a+b)+4tz\).
* On the C matching alone, use Zhu–Ren–Liu App A.2 integral crossing with the two cuts A,B transverse to it. Its piecewise cut ranks have normalized log widths \(x_A,x_B\) satisfying \(x_A^2+x_B^2\le4c^2+o(1)\). On powers, averaged widths retain this disk by convexity. Upper-bound both candidate local table out widths by \(D_A=2b+x_A+4sz,\ D_B=2a+x_B+4sz\). Since \(x_A+x_B\le2\sqrt2\,c+o(1)\), at least one of these is at most \(a+b+\sqrt2\,c+4sz+o(1)\). Choose it for that piece. The other graph matchings and the skew-triple tensors remain literal. Number of coefficient pieces at a fixed C matching base is polynomial in log base (App A). The entire mixed word may expand only its C blocks; the overhead contributes \(o(1)\) to the exponent as the common source base grows. This choice does NOT require both candidate cuts on an entire undecomposed word or any mixing of physical ownership.

Thus with \(K=99/70>\sqrt2\), we have the guaranteed bound
\[
 D=\min\{a_0P+K b_0Q'+4s l_0R,\quad 2a_0P+4t l_0R\}
\]
up to arbitrarily small base slack, deciding first whether to deform C by comparing these two quantities. If the second wins, keep C literal. Otherwise select A/B after expansion. Padding each input to exponent L is permitted; over every field the exact asymptotic rank upper (ACMVW Thm1.2) for the local trilinear pair table is
\[
 U(L,L,D)=\begin{cases}2 L^2/\sqrt{4L^2-D^2}& 0\le D\le\sqrt2 L,\\D&D\ge\sqrt2 L.\end{cases}
\]
Here the expression beyond \(D>2L\) is merely an upper bound (actual sharp exponent clipped at 2L); not needed. It includes local/out dimensions and cost of dot. It is convex on \(L>0,D\ge0\), by the perspective of the convex function \(2/\sqrt{4-u^2}\) for \(0\le u\le\sqrt2\) continuously joined with slope one to \(u\). In fact each polygon where one branch of D wins satisfies the stronger rational condition \(D^2\le4L^2(1-L^2)\), equivalent to \(U\le1\) for the acute branch, and sufficient for all branches since \(D\le1\). We can avoid needing the stronger inequality globally by convexity of U. The two polygons are triangles/quadrilaterals meeting along a segment from the edge P–Q' to the edge R–Q'. Check their five total vertices:
\[
 (1,0,0),\;(0,1,0),\;(0,0,1),\;
 \left({K b_0\over a_0+K b_0},{a_0\over a_0+K b_0},0\right),\;
 \left(0,{4(t-s)l_0\over K b_0+4(t-s)l_0},{K b_0\over K b_0+4(t-s)l_0}\right).
\]
The exact checker verifies \(0<L<1\), \(D\ge0\), \(4L^2(1-L^2)-D^2>0\) at all five; also \(D^2\le2L^2\), so acute formula applies throughout by convexity of \(D\le\sqrt2 L\). Consequently all mixed words have rank exponent at most 1 for both local pair tables, with a uniform strict slack at fixed constants. See below for making this asymptotic rank bound into actual finite arithmetic cost with uniformity. This is the reason for skewing the triples: it gives two uniformly cheap orientations while the literal C alternative handles C-heavy words. No scalar selector across all three cuts is used.

### 2.1 Uniform finite arithmetic realization

Fix the common integer base Q and finite witness family. Decompose each C base width by the cited integral polynomial at sufficiently large Q, use fixed coefficient pieces, finite number. All coefficient tensors for each local pair table are then grouped Kronecker products from a finite alphabet (one local trilinear factor per original source block, with the skew triple product treated as one fixed source block). For any chosen cut and mixed word of length n, the corresponding actual tables are \(\boxtimes_j B_j^{n_j}\) up to local coordinate permutations. Delete zero terms. For fixed large rounding integer H, choose \(q_j=\lceil Hn_j/n\rceil\) and \(m=\lceil n/H\rceil\); the word table is a coordinate restriction up to nonzero scalar from \((\boxtimes_j B_j^{q_j})^{\boxtimes m}\), setting surplus coordinates to any nonzero coefficient of each \(B_j\). The alphabet is fixed, so finitely many padded seeds. Their normalized log dimensions are at most the desired ones plus \(O(1/H)\) with constants depending on the fixed base alphabet. Apply the trilinear asymptotic rank upper to each seed, then a rank decomposition of a sufficiently large FIXED power, and use factored Kronecker coordinate sweeps for the linear encoding/decoding maps. Sweeps cost at most \(O(m)\) times the largest input/output/rank dimension of the resulting computation, times a fixed block constant; remaining bounded powers add only a fixed factor. For a proper trilinear tensor, the sharp upper \(U\) bounds all original dimensions here. This establishes finite trilinear pair-table computation for all sufficiently large n uniformly over rounded types; dot and sum over pieces. Take H→∞ and arbitrarily small base slack. Thus the regularized circuit cost of the finite direct sum source is at most \(J Q^{1+o_Q(1)}\), where J is number of source summands fixed independently of Q. No higher-order circuit subadditivity or submultiplicativity used.

## 3. Spectral dominance of the source portfolio: a Euclidean four-vector proof

Fix a spectral point \(\phi\) and scale its compatible CAT(0) space consistently. General unit-budget capacity \(F=\min_o\sum_i d(o,x_i)\) by Zhou Thm3.23. Let \(\mu_A,\mu_B,\mu_C\) denote the two-wire distance sums for the three matchings. Let \(G\) be the sum over four triples of their weighted median costs with weights \(s,s,t\) as in §1 (WITHOUT \(l_0\)). It suffices to show
\[
 \max(a_0\mu_A,a_0\mu_B,b_0\mu_C,l_0G)\ge h F. \tag{1}
\]
The first three are the exact graph spectral prices per log scale. Each triple's weighted general-format capacity is the supremum of prices of arbitrary actual trilinear tensors of the indicated log dimensions, by Zhou Thm3.23 on the induced spectral point. Therefore the fourth term can be approached arbitrarily closely by actual source portfolios, using finite powers for common scales.

At a median o, put \(r_i=d(o,x_i)>0\) and take the unit directions in the complete CAT(0) tangent cone. They are stationary for equal weights. Liu Thm6/Cor7 and its proof give **one** list of Euclidean unit vectors \(e_i\) with sum zero, such that pair distances between \(r_i e_i\) do not exceed original pair distances and each chosen-set weighted median cost on the comparison sites does not exceed the corresponding original cost. Apply with the set of all four indices; this covers all triples and all stated weights. Original distances from any center dominate its cone counterparts under the 1-Lipschitz logarithm map; equivalently the proof of Cor7 explicitly yields the no-increase claim for weighted medians. If any \(r_i=0\), attach private segments of length \(\epsilon>0\) to each original site in the CAT(0) space and move each mark to its new tip. Metric point gluing is CAT(0), needs no pricing hypothesis. For the unweighted four-point median, an interior point of a new segment cannot minimize: moving towards its attachment reduces three terms and increases one, net strict improvement. Each new radius is positive, and pair distances, weighted medians, F differ from original by \(O(\epsilon)\) by triangle inequality. The comparison proved for positive radii thus implies (1) by \(\epsilon\downarrow0\). The geometric comparison component of Thm6 is pure CAT(0) cone geometry, so this argument does not require extending tensor prices to the glued tips.

Any four Euclidean unit vectors summing to zero form a (possibly degenerate) disphenoid:
\[
 e_1=(u,v,w),\ e_2=(u,-v,-w),\ e_3=(-u,v,-w),\ e_4=(-u,-v,w),
\quad p=u^2,\ q=v^2,\ r=w^2,\quad p+q+r=1.
\]
To see this, take the three vectors \((e_1+e_2)/2,(e_1+e_3)/2,(e_1+e_4)/2\); pairwise orthogonal by equal norms and balance; they sum to e1 and reconstruct all four. The Klein-four subgroup of double transpositions preserves the full Gram matrix, therefore is realized by Euclidean isometries, and preserves each named matching and the heavy-leg rule. Every matching-distance sum is convex in the four radial lengths (sum of norms). The sum of weighted Euclidean triple median costs is also convex: for each triple jointly minimize the convex sum of distances in radial coordinates and center, and add. All four functions are invariant under this Klein-four action on radii. Averaging over the action replaces every \(r_i\) by \(F/4\), cannot increase any function, by Jensen. Hence it suffices to compute lower bounds at equal radii. By homogeneity take all radii 1, so \(F=4\).

The matching sums divided by \(F\) are \(\sqrt{1-p},\sqrt{1-q},\sqrt{1-r}\) respectively. All four weighted triples have the same price lower bound: their smaller-weight vertices form a side of length \(C=2\sqrt{1-r}\); the other sides are \(A=2\sqrt{1-p}\), \(B=2\sqrt{1-q}\). Put their small vertices at \((\mp C/2,0)\), and heavy vertex \((u_*,v_*)\) with \(v_*\ge0\). Then
\[
 u_*=(q-p)/\sqrt{1-r},\quad v_*^2=1+3r-u_*^2 .
\]
Use any three balanced Euclidean vectors of norms \(s,s,t\) as dual forces against the three sites (the center terms cancel, so gives lower bound for weighted median). Choose the small forces \((\mp g,-t/2)\), \(g=\sqrt{s^2-t^2/4}=\sqrt5/10\), heavy force \((0,t)\); rotate the whole force list to maximize the sum of dot products. The resulting lower bound \(f\) has square
\[
 f^2=(C g+t v_*)^2+t^2u_*^2
 =\frac9{25}+\frac7{25}r+
 \frac{4\sqrt5}{25}\sqrt{1+2r-3r^2-(q-p)^2}.
\]
Degenerate triangles follow by continuity, or are already covered by a matching. Since there are 4 triples and \(F=4\), the price \(G/F\) is at least \(f\).

If any first three terms in (1) attain \(hF\), done. Otherwise
\[
 p,q\ge A_0=1-(h/a_0)^2,\quad r\ge B_0=1-(h/b_0)^2,\quad r\le1-2A_0 .
\]
Consequently \(|q-p|\le1-r-2A_0\), which gives
\[
 f^2\ \ge\ {9+7r\over25}+{4\sqrt5\over25}
 \sqrt{4[(1-A_0)(A_0+r)-r^2]}.
\]
Right side is concave in r on that interval (radicand concave and nonnegative; check endpoints). Thus minimum at \(r=B_0\) or \(r=1-2A_0\). Exact rational squared tests in verify.py show BOTH values strictly exceed \((h/l_0)^2\); no floating-point comparison is used. This yields \(l_0G>hF\) and proves (1).

## 4. From portfolio capacity to arbitrary fixed tensor, avoiding an infinite alphabet

Take an arbitrary nonzero fixed fourth-order T of side at most n (use concise compression T0; recover fixed original local maps at exponent at most one by Zhou Lemma2.18). Fix \(c>1/h\) with any positive slack. For every spectral point, \(p_\phi(T_0)\le F_\phi\log n\). By (1), at least one of the source types has capacity at least \(hF_\phi\). For the skew-triple type, choose actual four trilinear witness tensors with the weighted log dimensions and prices approximating their capacities sufficiently closely at this \(\phi\); matchings already exact, and scales of the four witnesses can be aligned by taking suitable powers with arbitrarily small relative rounding loss. This gives a fixed source witness whose log price per its normalized base is strictly greater than \(p_\phi(T_0)/(c\log n)\). Include the three matchings regardless. At normalized spectral points \(F_\phi\ge1\) since diagonal unit-budget tensor realizes price one; if \(p_\phi(T_0)=0\), the strictly positive capacity is still more than enough. Prices of each fixed witness and T0 are continuous on the compact normalized spectrum. Thus finite subcover selects finitely many witnesses having the stated strict inequality collectively on the entire spectrum. Finite family depends on T0 and c, not on common scale Q. Powers of witnesses reproduce their price per log scale up to o(1), pad dimensions if necessary. Choose common base \(Q_m\) with \(\log Q_m/m\to c\log n\), chosen so rational log weights are integral powers for the graph sources; fixed finite witnesses raised to floor(log Q_m / their base log scale) guarantee actual dimensions no larger than their source budgets. Strictness of finite cover (positive minimum slack of the continuous maximum-price difference) absorbs rounding. Their direct sum \(S_{Q_m}\) is concise after taking concise compression of witnesses. For all spectral points and large m, \(p_\phi(T_0^{\boxtimes m})<p_\phi(S_{Q_m})\). By Strassen strict/asymptotic comparison and Zhou's concise restriction monotonicity and power rule,
\[
 \widetilde C(T_0)^m\le \widetilde C(S_{Q_m})\le J Q_m^{1+o(1)}.
\]
If any source tensor is nonconcise, first retain its original ambient maps to evaluate its coefficient circuit; concise compression is a coordinate/linear restriction and its original dimensions are bounded by source budgets. Its circuit is no larger in asymptotic exponent via Lemma2.18. We may choose block rational bases for the matching crossing and auxiliary witness scales by outward vanishing slack; all normalized inequalities have strict margins. Send m→∞ then c↓1/h. This gives the asserted 500/351. No assertion simultaneous sharpness of the geometric comparison or this new exponent; K4 unit bound is separate and unchanged.

## 5. Exact controls

Run bash replay.sh. The verifier checks the five convex-domain rational vertices with acute branch and strict width slack, both exact geometry endpoint inequalities via squared rational comparisons, and exact rational Klein-four/disphenoid and force-square identities on an enumerated suite of rational simplex points (algebraic square root handled symbolically). This validates constants and algebra, not the cited external theorems. Independently adversarially reviewed proof and exact reproducibility checks. No independent proof of the cited external theorems or hardware claim.
