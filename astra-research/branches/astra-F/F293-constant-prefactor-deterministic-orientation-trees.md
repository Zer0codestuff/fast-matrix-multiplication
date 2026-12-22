# F293 — A constant prefactor at the mean growth rate, in one deterministic tree

**Theorem.** In D791's physical transitive-orientation setting, let \(m>0\) be the mean row sum of the seed's positive coefficient table and \(B\) its largest atom. If \(B<m\), there is a **single infinite** orientation tree whose every depth-\(L\) prefix has maximal expanded coefficient weight at most \(Cm^L\), with \(C\) depending only on the seed. For a fixed rational seed with \(r>d\) (\(d\) output coordinates), a certified such prefix is obtained deterministically with \(O(r^L)\) exact rational operations on numbers of \(O(L)\) bits, hence \(O(r^L\operatorname{poly}(L))\) bit cost. There are no random trials, no knowledge of the input data, and no data-dependent orientation.

**D791 Strassen consequence.** Use its same rational gauge and dominating Frobenius coefficient table, with transitive physical row/column swaps. The deterministic bound is \(\Gamma_2<13\,(4.470367)^L\) at matrix size \(2^L\), with seven products per node. This replaces both the \(\sqrt L\) prefactor in D791 and the \(L^{.2114}\) estimate for whole-tree moment derandomization in F292. It does not improve the exponential base, claim the minimax constant 13, optimize the gauge, or measure numerical errors or runtime on hardware.

## 1. Condition on the existing prefix before orienting the new level

Normalize by \(m\), put \(\rho=B/m<1\), and let \(\Delta\) be the range of normalized row sums. After all orientations through depth \(L\) are fixed, for a word \(w\) of length \(L\) let \(c_v(w)\) be the normalized product of local atoms on path \(v\), for each arithmetic leaf \(v\). Then
\[
 0\le c_v(w)\le \rho^L,\qquad \sum_v c_v(w)=M_L(w),\qquad
 \sum_v c_v(w)^2\le \rho^L M_L,
\]
where \(M_L=\max_w M_L(w)\) for that actual fixed prefix. No random residual factors enter these inequalities.

Independently sample the orientations \(g_v\) **only at these leaves**, for the next depth. For a fixed extended word \((w,x)\), its normalized increase over \(M_L(w)\) is
\[
 Y_{w,x}=\sum_v c_v(w)\big(S_{g_v^{-1}x}-1\big)
\]
where \(S_x\) is the corresponding local normalized row sum. For fixed \((w,x)\) these are independent centered summands conditioned on the known prefix, with ranges of length \(\Delta c_v(w)\). Thus
\[
 \Pr(|Y_{w,x}|\ge z\mid\text{prefix})
   \le 2\exp[-2z^2/(\Delta^2 \rho^L M_L)] .
\]
This square-sum calculation is about extending one step, not the distribution of an entire independently sampled depth-\(L\) tree at a fixed word from F292. The increments decay because every individual existing path carries a strict contraction \(\rho^L\), although total mass need not decay.

## 2. A fixed even moment suffices for deterministic selection

Take any fixed even integer \(k\) with \(\eta=d^{1/k}\sqrt{\rho}<1\), which always exists. If \(\Delta=0\), every normalized output mass is identically 1 and no selection is needed. Otherwise the tail integral gives
\[
 \mathbb E |Y_{w,x}|^k \le 2(k/2)!\,(\Delta^2\rho^L M_L/2)^{k/2}.
\]
Minimize by conditional expectations the sum of these moments over all \(d^{L+1}\) words. The exact conditional-moment DP of F292 applies to the signed increments: along the pre-existing upper tree its coefficients are fixed and nonnegative; terminals at the new level carry the signed values \(S_{g_v^{-1}x}-1\). Exterior context coefficients can now be negative. This is harmless: the global objective is an even moment, nonnegative at each realized tree, and conditional expectation requires linearity of the **context**, not positivity of its entries. The update after solving each sibling uses its now-fixed moments, not the earlier unconditional moments. At each new leaf choose its orientation minimizing the conditional objective; the old score is the uniform average over candidates. Consequently a deterministic choice gives, simultaneously,
\[
 M_{L+1}\le M_L+K\eta^L\sqrt{M_L},\qquad
 K=d^{1/k}(2(k/2)!)^{1/k}\Delta/\sqrt 2.
\]
Use \(\sqrt{M_{L+1}}\le\sqrt{M_L}+K\eta^L/2\), with \(M_0=1\), to get
\[
 C=\big(1+K/[2(1-\eta)]\big)^2.
\]
Extending the same accepted prefix rather than choosing an unrelated tree for each \(L\) provides simultaneous deterministic coverage of **all depths**.

For the work bound, at each existing node the conditional moment arrays are indexed by the remaining output suffix (including the next-level coordinate), and \(k\) is now constant. Update contexts and aggregate child table moments in \(O(d^{\text{remaining height}})\) rational operations at each node, with seed-dependent constants, by the binomial formula of F292. This totals \(O(r^L)\) for choosing one further layer when \(r>d\) and remains \(O(r^L)\) when summed up to depth \(L\). Each monomial in a degree-\(k\) conditional moment involves at most \(k\) paths of length \(O(L)\), fixed denominators, and at most \(k\) terminal probability factors. Its exact integer numerator/denominator bit bound is \(O(L)\) for the fixed seed, including path multiplicities and aggregation over outer words. There is no claim of small memory relative to the expanded tree. The signed replay tests the identity of score differences for the nonuniform currently fixed siblings.

For the D791 rational dominating table, \(\rho<.453<.674^2\) and \(\Delta<.838\). Taking \(k=12\) gives \(d^{1/12}<9/8\), \((2\cdot6!)^{1/12}<1.835\) and \(\sqrt2>1.414\). Thus \(\eta<.75825\) and \(C<93208617200521/7478452824976<12.464<13\); rational arithmetic verifies the bounds and the exact table's \(m<4.470367\). All original coefficient weights are pointwise bounded by that table, so its deterministically chosen physical orientations also bound the true expansion.

## 3. Random-prefix interpretation and scope

With all orientations sampled iid, the same conditional increment argument gives a finite **random** supremum constant almost surely: choose a summable failure budget \(O((L+2)^{-2})\) in the conditional union bound, then by first Borel–Cantelli all but finitely many levels satisfy a summable upper bound for increments of \(\sqrt{M_L}\). This does not contradict F292's unbounded Weibull tail for one word: the global supremum constant is random, not bounded uniformly over all independent realizations. A deterministic constant and algorithm are supplied by §2 instead of relying on this almost-sure fact. When \(B\ge m\), \(\rho<1\) is not available at the mean; no constant-prefactor assertion is made for those endpoints.

Independent exact replay `f293-replay/check_levelwise_constant.py`: actual rational D791 table with fixed \(k=12\) and \(k=4\) for finite levels, plus a table with a high second row mass (\(Q_{\max}>1\)). It compares all final signed increments with literal expansions, tests 549 conditional context identities including negative coefficients, and certifies the numerical constant by integer powers and rational intervals. This is a fixed-seed extension in the framework of D791/F292 and of standard bounded-summand martingale estimates; no general probability priority is claimed. No publication.
