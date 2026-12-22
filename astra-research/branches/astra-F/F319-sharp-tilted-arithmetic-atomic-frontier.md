# F319 — Sharp arithmetic versus atomic amplification frontier for adaptive recursion

This is a general result about switching between two exact formulas of the same block size anywhere in a computation tree. It characterizes the **atomic score** cost frontier rather than ordinary rank, or the largest attainable floating-point error. It also improves the concrete max-entry signed DPS/schoolbook bound below F318 once its two input-frame scores are kept separate.

## 1. Two-rule optimization, exactly including the endpoint

The fast rule has \(R\) children with positive edge scores \(\lambda_1,\ldots,\lambda_R\). The fallback rule has \(r>R\) children, all with the same positive edge score \(\lambda_0\). The score of a path is the product of its edge scores. A policy can choose its rule at any node, depending arbitrarily on its previous labels, the depth, and the rest of the tree. Define \(T_L\) to be its number of depth-\(L\) leaves. Assume the fast score profile is nonconstant and at least one fast score is above \(\lambda_0\). Let \(c=r/R\), and define
\[
  \frac1R\sum_t(\lambda_t/\lambda_0)^{\theta_*}=c,\qquad
  B_*=\lambda_0 c^{1/\theta_*}.
\]
There is a unique \(\theta_*>0\) by strict convexity, the value \(1<c\) at zero, and unbounded growth at infinity. It is not necessary that every fast score exceed \(\lambda_0\), or even that the unweighted mean log ratio be positive.

**Theorem.** Under the uniform arithmetic condition \(T_L=O(R^L)\), the infimum of possible exponential worst-path score bases is exactly \(B_*\). At this base, for any nondecreasing \(H_L\ge1\) satisfying \(\log H_L=o(L)\), there is a simultaneous bound
\[
  \max_{p:\,|p|=L} \prod_{e\in p}\lambda_e
  = O(B_*^L H_L)
\]
for a policy with \(T_L=O(R^L)\) **if and only if** \(\sum_L H_L^{-\theta_*}<\infty\). The arithmetic constant can be made arbitrarily close to one in the existence direction, at the cost of a larger path-score prefactor. Thus constant factors and \(O((1+L)^{1/\theta_*})\) both fail exactly at the frontier; \((1+L)^{1/\theta_*}(\log(L+2))^{(1+\varepsilon)/\theta_*}\) suffices for any fixed \(\varepsilon>0\). For any base strictly above \(B_*\), a constant path-score prefactor suffices.

## 2. A change of path measure pays for fallback only where needed

For any trial \(B>\lambda_0\) and \(\theta>0\), set \(h_L=B^{-L}\prod_{p}\lambda_e\) along a path. Put
\[
 f_D=\frac1R\sum_t(\lambda_t/B)^\theta,\qquad
 f_S=c(\lambda_0/B)^\theta .
\]
Under a **tilted** auxiliary path law, choose each fast child with probability \((\lambda_t/B)^\theta/(R f_D)\) and each fallback child uniformly. No randomized matrix inputs are involved. A prescribed path then has probability
\[
 R^{-L}h_L^\theta f_D^{-N_D} f_S^{-N_S}.
\]
At \(B=B_*,\theta=\theta_*\), both factors are 1 for any adaptive policy. In particular the normalized number of fallback internal vertices at depth \(L\) is exactly \(\mathbb E_*[h_L^{-\theta_*}\mathbf 1_{\{S\text{ at }L\}}]\). With \(t_L=T_L/R^L\), the exact count recurrence is
\[
 t_{L+1}-t_L=(c-1)R^{-L}\#\{S\text{ vertices at depth }L\}.
\]
Choose fallback only if \(h_L\ge H_L\) (and fast otherwise). Its next score ratio decreases by \(\lambda_0/B_*<1\). On a fast step the ratio grows by at most \(\max_t(\lambda_t/B_*)\); nondecreasing \(H_L\) therefore gives the stated all-path cap. The count increment is bounded above by \((c-1)H_L^{-\theta_*}\). Multiplying all thresholds by a sufficiently large constant reduces the total overhead to any desired constant above one; it changes only the path prefactor.

For a base strictly above \(B_*\), keep \(\theta=\theta_*\). Both \(f_D,f_S<1\). Define the nonprobabilistic mass \(M_L=R^{-L}\sum h_L^\theta\). Its loss on fallback vertices is at least \((1-f_S)R^{-L}\sum_S h_L^\theta\); all fast mass only decreases. With a fixed debt threshold \(H\), summing losses pays every fallback count with multiplier \(H^\theta(1-f_S)\), which proves a uniform arithmetic bound and constant path prefactor. Equivalently start scaled debt \(h_0<1\) and use threshold 1; take \(h_0^\theta\) small. This proof generalizes directly to several scores: fallback if **any** exceeds its threshold, charge its count to a triggering score, and sum the per-score mass losses. At equality for any score use its summable time-varying threshold and its own tilted law. If a score has \(f_D\le1,f_S=1\), weighted mass is nonincreasing and the same summable estimate follows directly, without equality of the path law.

## 3. No policy can beat the score frontier, including its prefactor

If \(B<B_*\) and \(B>\lambda_0\), choose \(\theta=\log(c)/\log(B/\lambda_0)\), so \(f_S=1\) and \(f_D>1\) by the unique positive root above. Suppose the path cap is \(h_L=O(1)\). Under the resulting tilted law, the probability of selecting a fallback node at depth \(L\) is \(\le C^\theta R^{-L}\#S_L\), because \(f_D\ge1,f_S=1\). Uniform arithmetic work and the count recurrence make this probability summable: there are only finitely many fallback steps almost surely. Under the tilted distribution of fast labels, the log drift of \(\lambda_t/B\) is \(\mu=(d/d\theta)\log f_D>0\), by strict convexity and \(f_D(\theta)\ge f_D(0)=1\) at positive \(\theta\). Pre-sample independent fast labels in arrival order, so the strong law applies no matter when the policy calls the fast rule. With finitely many fallback steps the almost-sure positive log drift contradicts the path cap. This also excludes anything at or below \(\lambda_0\), or any subexponential prefactor below \(B_*\), by moving to a larger trial base still below \(B_*\).

At \(B=B_*\) the same drift is positive under the exact tilted law. Suppose \(h_L\le C H_L\), with nondecreasing subexponential \(H_L\). Put \(\nu=\log(B_*/\lambda_0)>0\). Along almost every tilted path the log score is
\[
 \log h_L=\mu N_D-\nu N_S+o(L).
\]
This follows from the same arrival-order strong law (if the number of fast visits is bounded, absorb their finite sum into \(o(L)\)). Thus \(\liminf N_S/L\ge\mu/(\mu+\nu)>0\). Any nonincreasing weights \(H_L^{-\theta_*}\) with divergent total still have divergent total along a subset of positive lower density, by summation by parts. The exact count identity and Tonelli then force
\[
 \sum_L R^{-L}\#S_L =
 \mathbb E_*\sum_L h_L^{-\theta_*}\mathbf 1_S
 \ \ge C^{-\theta_*}\,\mathbb E_*\sum_L H_L^{-\theta_*}\mathbf 1_S
 \ =\infty.
\]
This contradicts uniform arithmetic work. It proves necessity of the same summability criterion as in the construction. All lower bounds are on edge-score products, not on the sign-cancelled norm of an arbitrary different formula.

## 4. Transfer to signed frames and concrete DPS example

For a fixed bundle of signed PSD frame families of a bilinear formula, take a separate score for each atom family (the maximum atom norm over the relevant output digits). Assume the local signed-orientation mean of each atom sum is \(\preceq B_i I\), and choose arithmetic guards that cap the corresponding path atoms by \(O((L+1)^{k_i} B_i^L)\). The guards depend on the product labels, not the physical orientations or query output, so conditional choices of the new orientations remain independent. Exactly as in F318, the conditional mean of a new frame is \(\preceq B_i\Gamma\otimes I\), and its range and variance are bounded by absolute seed constants times the previous atom cap and that cap times \(\|\Gamma\|\), respectively. Matrix Bernstein with log tail \(K(L+1)\) unions over every output and frame dimension, both exponential in \(L\). The resulting recurrence after division by \(B_i^{L+1}\) is
\[
 d_{L+1}\le d_L+C\sqrt{(L+1)^{k_i+1}d_L}+C(L+1)^{k_i+1} .
\]
By squaring a bound on \(\sqrt{d_L}\) or direct cubic-style induction, \(d_L=O((L+1)^{k_i+3})\). Thus polynomial debt envelopes do not change signed exponential bases. The alternating score guards and orientations can be fixed independently in that order. If a numerical seed is used with exact algebraic coefficients and algebraic guard constants, orientation feasibility may be tested in exact arithmetic; no fast search or computable comparison for arbitrary unspecified real parameters is promised.

For the concrete DPS max-entry case of F318, let the frame reweighting factor favor the impoverished input mass by \(45/32\) (and the reciprocal on the opposite inequality). Instead of a single maximum across the two input legs, let each use its **own** score \(\max_x\|P_{x,t}\|\) or \(\max_x\|Q_{x,t}\|\). The two distributions are the same, in units of \(\sqrt2\):
\[
 (1)^8,\quad(45/32)^{16},\quad(45/64)^8,\quad(2)^{12},\quad(32/45)^4 .
\]
The two mean diagonals on matching and nonmatching physical indices, respectively, are \(\sqrt2\,(58381/46080,44233/46080)\). Take \(B=(58381/46080)\sqrt2\) and \(\theta=1/2\). The exact interval replay bounds the DPS and schoolbook normalized moment factors by \(0.999951\) and \(0.996098\), both below one. Separate guards initialized at \(2^{-20}\), using a single fallback level if either debt reaches 1, therefore pay for all fallback counts via the two mass losses. It gives \(T_L<(6/5)48^L\) for all depths. Both atom caps are \(O(B^L)\) and the signed max-entry propagation base per binary size level is at most \(\sqrt B=1.3385574900\ldots\), improving the \(1.3597020\ldots\) single-score F318 upper. State the two norms as before: input Frobenius, output max-entry. The exact-work unreset tree has also the F318 first-order actual-error result. A repeated finite macro yields bona fide finite-\(u\) forward bounds at any larger base and any arbitrarily small positive arithmetic exponent slack, as in F318; it is not a uniform finite-\(u\) statement at the exact unreset exponent.

## Reproduction and prior-art limits

Run `python3 f319-replay/check_tilted_frontier.py`. A rational test with \(R=3,r=4,\lambda=(1/2,1,5/2),\lambda_0=1,\theta_*=1,B_*=4/3\) traces the exact tilted count identity through depth 32, 5978 score states, and a summable quadratic threshold. The separate DPS score/mean and radical moment bounds are independently computed from the exact published coefficient triplet pinned and signed-Brent checked in F316.

Nonuniform fast-MM recursion and even switching rules are prior (see [Ballard et al.](https://arxiv.org/abs/1507.00687), §4.1 and §4.5); martingale/change-of-measure methods also are not claimed new. The checked contribution is the exact score/work frontier with its if-and-only-if endpoint envelope, and its signed-PSD implementation/refinement on this exact tape. No verified priority assertion for arbitrary branching models, no unrestricted stability lower, and no publication.
