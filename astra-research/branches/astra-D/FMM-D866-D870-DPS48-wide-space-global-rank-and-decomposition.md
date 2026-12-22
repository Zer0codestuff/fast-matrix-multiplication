# D866–D870 — Global rank and decomposition classification in the moving DPS48 packet's natural UV space

For the specific 24-moving-product tensor \(T_P\) of D862, let \(L\subset\operatorname{Mat}_{16\times16}(\mathbb C)\) be the span of its native UV dyads and all their dyads along the exact 24-slot arc with the gauge of D862. This is a fixed 36-dimensional **linear space of the paired factors**, not a restriction on the output leg. Within this space:

1. Exact rank of \(T_P\) **with all UV dyads constrained to L** is 24.
2. Every exact 24-term decomposition in L is, up to term order and independent reciprocal rescaling, one of the explicit D862 arc members at some \(t\in\mathbb C\setminus\{-1\}\). Its projective output factors are forced even though they are not assumed fixed.
3. No unconditional rank-24 assertion about \(T_P\), which may admit some decomposition with UV dyads outside L. In particular no new unconditional rank for 4-by-4 multiplication, or all nearly related subspaces, follows.

## 1. The ambient space, and the auxiliary local tests

Clear denominators in the rational 24-moving-slot representative. For each leg pair take all coefficient dyads along the arc plus the native ones. The exact dimensions of these joint coefficient spans are 36 for UV and 30 for each of UW,VW. One univariate minor at each size proves that the combined native and t-packet span has the same dimension for every \(t\ne0,-1\): the minor becomes a nonzero constant after deleting its factors of t and t+1. Thus the quotient dimensions of the actual displayed packet are \((12,6,6)\) as measured against the original 24 native paired dyads. D866's rank upper uses the **entire coefficient span**, not unverified generic rank.

In UV, the 24 native dyads are independent. At each such point, the rank-one tangent in the 36-space is two-dimensional affine (one projective). The exact rank lower 34 on the restricted Jacobian matches the two explicit directions: scaling and its displayed nontrivial arc derivative. Modulo the initial 24-dyad span, the coupled CP condition on these 24 directional coefficients has rank 23, verified by a modular minor and the exact common derivative. This independently proves local arc completeness inside L even if the output factors are initially permitted to vary. It does not by itself prove the global classification below.

## 2. Rank-one label gates

Choose a Q-basis of L whose first 24 vectors are the native pair dyads \(d_i\). For each i, the span of all coefficients from the other 23 arc dyads has codimension one in L; construct its exact annihilating functional \(\lambda_i\) normalized by \(\lambda_i(d_i)=1\). It follows \(\lambda_i(d_j)=0\) for \(i\ne j\). The replay verifies those evaluations and all the annihilation equations on the known other curves.

For every pair of distinct labels \(i,j\), the quadratic polynomial \(\lambda_i(M)\lambda_j(M)\) in the 36 basis coordinates is a Q-linear combination of the \(2\times2\) rank-one minors of M. This is an explicit coefficient identity: choose 589 raw minor rows, rationally reconstruct coefficients for all 276 products, then check every coefficient over Q after clearing denominators. A second script verifies the finished certificates without modular solves or CRT. Therefore any rank-one \(M\in L\) has at most one nonzero gate. It may have **no** nonzero gate; such a product cannot help cover a label in a minimal decomposition.

Since
\[
  (\lambda_i\otimes\mathrm{id})(T_P)=W_i\ne0
\]
for each of the 24 labels, an exact decomposition must use a dyad with nonzero gate i for every i. At most one label per dyad gives the rank lower 24 in L. In an exact 24-term decomposition, normalize the unique dyad in gate i to \(\lambda_i(M_i)=1\); then its third factor is necessarily \(W_i\), simply by applying the same functional to the tensor equality. This conclusion allows arbitrary starting third factors.

## 3. Complete nonzero-label charts

For an individual gate i, after setting all other \(\lambda_j=0\), the remaining linear space has dimension 13: its native line plus the 12-dimensional common zero-gate kernel. The coefficient span of the known i-th moving UV dyad has dimension 2 for 20 of the labels and 3 for the four labels 33, 39, 40, 43 (zero-based). A second exact set of minor row identities proves that, on this 13-dimensional label space, the product of \(\lambda_i\) with **each** linear equation cutting out that local coefficient span is in the rank-one quadratic minor span. Hence with a nonzero i-gate, every rank-one matrix lies in the displayed rank-2/3 local coefficient span. There are exactly 260 such linear-on-label forcing identities (20 times 11 plus 4 times 10), checked exactly with their rational coefficients.

For a 2-dimensional span, its projective line is exhausted by the degree-one parametrization of the known curve; all its points are rank one, with any gate-zero points omitted from the i-chart. For each of the four 3-dimensional spans use its primitive degree-two coefficient vectors as basis. A certified nonzero \(2\times2\) minor restricts to a multiple of \(c_0c_2-c_1^2\), and all other minors vanish on the standard conic \([1:t:t^2]\) and its projective completion. Thus the nonzero-label locus is exactly the corresponding conic minus its gate-zero points. This step does not classify the common zero-gate rank-one locus, and it need not do so for a 24-term decomposition.

## 4. Global intersection of the four conics is just the common arc

The 24 dyads just forced lie in the explicitly displayed individual spans of total formal coefficient count 52 before imposing the tensor constraint. With output factors forced to \(W_i\), tensor equality is a **linear** equation on those 52 scalar coefficients. Its rank is exactly 47: the replay gives a nonzero 47-dimensional modular minor, a base solution, and a rational nullspace of dimension 5 verified against every one of the 4,096 tensor-coefficient rows. Thus the affine solution space is exactly 5-dimensional, not an upper/lower estimate based on a truncated jet.

Take the five free coordinate deviations \(x_0,\dots,x_4\) given by the zero-based coefficient indices \(34,41,44,47,51\) in the 52 coefficient list. For the conic of label \(33,39,40,43\), respectively, the three coefficients are identically
\[
  (\,2(1-x_4),\,2x_4,\,x_j\,),\qquad j=0,1,2,3.
\]
Its conic equation gives \(x_j(1-x_4)=2x_4^2\). It forbids \(x_4=1\) and therefore determines all four \(x_j=2x_4^2/(1-x_4)\). The original common arc has \(x_4=t/(1+t)\), which maps the entire regular \(t\)-line bijectively to the allowed \(x_4\)-line. Replaying all 52 coefficient functions after this substitution verifies that the unique solutions of these necessary constraints are precisely the explicit known arc solutions. In particular no extra branch appears from projective endpoints of individual lines or from line-conic coordinate choices. The classification is global in L but cannot be extrapolated to other paired-factor spaces.

## Reproduction files (Mac, local only)

- D866 exact quotient-depth: verify-D866-DPS48-packet-arc-quotient-depth.json (1243001c...).
- D867 local tangent and CP slaving: verify-D867-DPS48-wide-space-local-arc.json (66775fd1...).
- D868 exact label isolation: verify-D868-DPS48-wide-space-label-isolation.json (b1880c66...); replay_D868_DPS48_wide_space_label_isolation.py verifies the supplied rational dual identities without the CRT generation step.
- D869 exact individual gate curves: verify-D869-DPS48-wide-space-label-loci.json (2b0e9c37...).
- D870 exact 47-rank linear slice, conic solve, and 52 rational function comparisons: verify-D870-DPS48-wide-space-global-arc.json (736b71bf...).

