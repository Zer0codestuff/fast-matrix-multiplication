# F315 — Signed classical Strassen propagation has exact bases 2 and sqrt(8) under physical signed flips

**Theorem.** Enlarge the F311 classical ±1 Strassen orientations to allow exact sign changes on each of the three physical two-coordinate spaces as well as their index flips (group of 64 relative choices). The optimal exponential **signed frame propagation rates**, with input Frobenius norms, are exactly \(2\) for max-entry output and \(\sqrt8\) for Frobenius output. One deterministic infinite signed orientation schedule achieves both up to \(O((L+1)^2)\) factors at every depth \(L\). The lower rates here are for propagation of independently norm-bounded child product defects with signed block maps kept intact, **not lower bounds on actual floating-point error**.

Consequently, for **any fixed** \(b_\infty>2\) and \(b_F>\sqrt8\), there is a *single* finite exact classical macro, fixed padding/tails and a constant \(u_0>0\) such that its repeated recursive evaluation satisfies
\[
 \|\widehat C-AB\|_{\max}\le C_\infty u b_\infty^L\|A\|_F\|B\|_F,\qquad
 \|\widehat C-AB\|_{F}\le C_F u b_F^L\|A\|_F\|B\|_F
\]
for all depths L and \(0<u\le u_0\) in the usual real relative-rounding model with exact signs and no overflow/underflow. The macro uses the same \(7^L\) products and \(O(7^L)\) additions, and one fixed controller once chosen. Macro size, constants and required precision depend on the target rates; no practical-u or observed-accuracy claim. The limit rates improve the classical fixed small-macro signed certificates of F309 as \(u\downarrow0\), without equating signed propagation to the larger absolute kernels of F311 or changing the rank.

## 1. Physical sign covariance and the one-level signed frame table

For trace output coordinate \(x=(j,i)\), multiply the A coefficient at \((i,k)\) by a row sign times a shared-coordinate sign, the B coefficient at \((k,j)\) by the same shared-coordinate sign times a column sign, and the W coefficient at \((j,i)\) by that column sign times the first row sign. The index swaps are the same physical permutations as in F311. Since each physical sign occurs twice in every surviving coefficient of \(AB\), the oriented tensor is exact. A global sign of one space has no effect on a Gram, so use one relative sign bit per physical space, in addition to its swap bit. All 64 signed formulas contain only \(0,\pm1\).

For max-entry output, per coordinate \(x\) the signed singleton frame atoms are
\[
 L_{x,t}^A=|W_t[x]|U_t U_t^\top,\qquad
 L_{x,t}^B=|W_t[x]|V_t V_t^\top .
\]
They are PSD rank one or zero, with norm at most 2. Average their sum over independent physical swaps and relative sign bits. Off-diagonals vanish because for distinct A coordinates there is a row or shared sign appearing once (analogously for B); the resulting mean diagonal entries are \(7/4\) or \(3/4\) with top \(7/4<2\), for each x and either leg.

For Frobenius output, use D815 weighted Cauchy with W singled out and pair \(U\otimes V\), and weights \(a_0=a_5=a_6=1,\ a_1=\cdots=a_4=2\) in the classical order (term 0 is the diagonal-product term). In particular terms 5 and 6 have squared paired norm 4, not 2, so their weights must not be doubled in this certificate. The two frame atom families are
\[
 L_t^W=a_t^{-1}W_t W_t^\top,\qquad
 L_t^{UV}=a_t(U_t\otimes V_t)(U_t\otimes V_t)^\top .
\]
The singleton has atom norm at most 2 and mean \(2I\) (critical equality). The pair has atom norm at most 4 and its mean has diagonal entries \(9/4\) or \(5/4\), with no off-diagonals, hence norm \(9/4<4\). For the pair the shared sign on both factors means *some* off-diagonal entries are not eliminated by character parity alone; one must compute their exact signed averages. The supplied exact replay verifies all entries, including these zeros; no independent sign per whole A,B coordinate is assumed. The Frobenius weights multiply along a macro path.

## 2. One signed schedule with both frame caps

Fix an oriented prefix. For each of the four types of frame, its depth-\(L\) matrix \(\Gamma\) is the sum of PSD rank-one tensor products \(L_p\) over all arithmetic paths (with fixed output word for the per-entry frames); every \(L_p\) has norm at most \(B^L\), where \(B=2\) or 4 is the corresponding local atom cap. Pick independent uniform orientation signs and flips for the next new arithmetic nodes. The next frame is
\(\sum_p L_p\otimes\Xi_p\), where \(\Xi_p\) is the sum of the appropriate local atoms, at the relevant last output letter if needed. Its conditional mean is \(\Gamma\otimes\overline\Xi\) and has norm \(\le a\|\Gamma\|\), \(a=7/4,2,\) or \(9/4\). Bounds \(\|\Xi_p-\overline\Xi\|\le14B\le56\) suffice. For the centered sum the matrix Bernstein variance obeys
\[
 \left\|\sum_p\mathbb E[(L_p\otimes(\Xi_p-\overline\Xi))^2]\right\|
 \ \le\ 56^2 B^L\|\Gamma\|
\]
because \(L_p^2\preceq B^L L_p\); no rank or diagonality of the whole frame is asserted after conditioning.

Use [Tropp's matrix Bernstein inequality](https://arxiv.org/abs/1004.4389), with dilation or the self-adjoint two-sided estimate, at tail parameter \(16(L+1)\). Dimensions are \(\le16^{L+1}\) and there are two per-output tests for each of the \(4^{L+1}\) words and two full-frame tests. The union of the failures has probability strictly below one, so one assignment of the new orientations works simultaneously for the four families and all words. Its new norm at any chosen test satisfies
\[
 \|\Gamma_{\rm next}\|\le a\|\Gamma\|
      +320\sqrt{B^L\|\Gamma\|(L+1)}
      +600(L+1)B^L .
\]
For \(D=2^{24}\), the strict frames (both entrywise frames and the UV pair) preserve \(\|\Gamma\|\le D(L+1)B^L\), since \(a\le B-1/4\) and \(320\sqrt D+600<D/4\). For the critical W singleton instead take \(\|\Gamma\|\le D(L+1)^3 2^L\). Its increment above twice the previous upper bound is at most \((320\sqrt D+600)(L+1)^2 2^L\), absorbed by the change of the cubic polynomial, \(2D[(L+2)^3-(L+1)^3]2^L\). The depth zero Gram is \([1]\). Thus one consistent infinite schedule works at all depths. It can be chosen deterministically by first feasible orientation assignment with exact frame comparisons at each level, with no efficient-search claim. No distributional claim is made about roundoff or actual inputs.

For max-entry propagation, weighted or unweighted Cauchy on the two signed input frame traces gives a factor \(\le D(L+1)2^L\) for every expanded output word. For Frobenius propagation, apply the D815 weighted split with W singleton and \((U,V)\) pair to the expanded signed macro; the two frame caps are \(D(L+1)^3 2^L\) and \(D(L+1)4^L\), so the factor is \(\le D(L+1)^2(\sqrt8)^L\). These frame inequalities on scalar coefficient matrices hold for any Frobenius block arrays of a recursive macro, via PSD Grams of trace equal to the squared input/dual norms.

**Matching exponential lower in this propagation model.** In any orientation tree always follow term 0. Its exact factors have Euclidean length \(\sqrt2\) in each of the three legs at every level, irrespective of the selected physical signs or swaps. For max-entry choose output digits where that term's output coefficient has magnitude 1, and align the two unit input vectors with its two expanded signed forms. Its one term already contributes \(2^L\) to the positive sum of signed-form magnitudes used to bound child defects. For Frobenius output additionally align the unit dual with its expanded signed output. The same lower is then \((\sqrt8)^L\). The full propagation quantities are sums of magnitudes/dual norms, so other terms cannot invalidate these lower witnesses. These are not assertions about rounding perturbation factors achieving those adversarial alignments in an execution.

## 3. Turn the propagation result into a genuine finite-u recursive error upper

Fix \(b_\infty>2,\ b_F>\sqrt8\), and choose one finite depth \(s\) prefix of the shared schedule with both signed factors \(g_\infty\le D(s+1)2^s<b_\infty^s\), \(g_F\le D(s+1)^2(\sqrt8)^s<b_F^s\). Repeat this exact signed macro at every macro depth. With naive signed local sums, input transformed paths use at most \(s\) rounded binary additions each, output reconstruction ones at most \(3s\). The D815/D817 error splitting (F308 audit) applies verbatim to this fixed macro, giving either output's normalized error recursion
\[
 E_{j+1}\le[g+\eta G]E_j+\eta G,\qquad \eta=(1+u)^{5s}-1 .
\]
Here \(G\) is any finite absolute macro bound for the input/output perturbations. One common safe choice is \(G=15^s\) because the sum of products of Euclidean lengths in one ordinary seed is \(2\sqrt2+12<15\), invariant under these physical signed permutations, and powers dominate every schedule by triangle. No cancellation needed for the perturbative groups. Nonzero signed forward errors are propagated by the signed \(g\) frame bounds; comparisons at order \(u\) are not formed by cancelling rounding terms.

By continuity fix \(u_0>0\) small enough so \(g+\eta G<b^s\) for both norms and all \(0<u\le u_0\). The same geometric-series recurrence gives a uniform \(C u b^L\) upper (finite leftover tail prefixes only change the prefactor). This proves the claimed finite-\(u\) existence without \(L u\ll1\). Since \(s\) is fixed after choosing target bases, the schedule has fixed description and computing it is setup; actual products and additions obey the ordinary Strassen recurrence. One cannot take \(s\to\infty\) at fixed u in the perturbation term and claim exactly the limit base. If desired a \(u\)-dependent macro depth proportional to \(\log(1/u)\) gives an explicit asymptotic upper base \(B_0+O(\log\log(1/u)/\log(1/u))\), \(B_0=2\) or \(\sqrt8\), by bounding \(u(15/B_0)^s\to0\); the prefactor and setup then also depend on u.

## Replay and scope

The replay verifies all 64 precise signed physical orientations against signed Brent coefficients, all singleton and pair mean Gram entries and atom bounds (including shared-inner sign correlation), and a two-level exact matrix-bank variance fixture. F308 validates the underlying finite-u signed-frame proof; F311 is about absolute kernels and has different exact lower rates. D825's stochastic first-order RMS problem is different. [Tropp](https://arxiv.org/abs/1004.4389) supplies the matrix inequality; signs as stabilization or input randomization are not claimed new in themselves. No result concerns a fixed practical precision independent of the desired rate, a new rank, actual timing, or adversarial reproducibility of a rounding-error trajectory. No publication.
