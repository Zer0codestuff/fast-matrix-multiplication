# Deterministic high-accuracy arbitrary ℓ_p regression in truly matrix multiplication time

28 December 2026. **Stronger theorem.** Every assertion of the companion's theorem holds with a deterministic worst-case \(m^{\omega+o(1)}\operatorname{polylog}(m/\epsilon)\) arithmetic bound rather than Las Vegas expected time. The algorithm returns a literally feasible, verified relative solution, for every fixed \(1<p<\infty\), arbitrary real coefficient spread, in the same fixed-power real arithmetic model. It uses no random variables, mirror steps, residual sampling data structure, or dynamic inverse maintenance. This is a material strengthening and simplification of the preserved proof, not another small-format result. As before, no finite-bit time, accuracy-uniform p-dependence, or hardware claim. The scope is explicit dense optimization of the actual p-norm objective, not randomized or deterministic sketches or a coordinatewise estimator of a least-squares solution.

**Direct prior.** The exact nonlinear convex transformation and refinement in the [base proof](README.md) are retained. The generic deterministic Gauss–Southwell rule and its standard ℓ1-strong-convexity analysis are classical; see [Nutini–Schmidt–Laradji–Friedlander–Koepke, ICML 2015, §§2–3 and §5](https://proceedings.mlr.press/v37/nutini15.html). We make no new claim for that rule in isolation, generic coordinate descent, or splitting/envelope formulations (e.g. [Giselsson–Fält, Envelope Functions: Unifications and Further Properties, 2018](https://doi.org/10.1007/s10957-018-1328-z)). The new point is a dimension-sharp **sublevel ℓ1 curvature inequality for the transformed affine p-regression residual problem**. The rule then needs only \(O_p(m\log m)\) cheap coordinate steps, even when the ordinary Euclidean condition number and entry spread are arbitrarily bad. The base direct prior gives the full \(2211.03963\) Theorems 1.2/5.1 comparator: its headline at then-current \(\omega\approx2.37\) does not give the true-MM rate at \(9/4\). It also credits the AKPS residual refinement and December 2026 JKZ truly-MM-time LP algorithm. Current direct 2025–26 arXiv/GitHub searches on deterministic p-norm regression, Gauss–Southwell and truly-MM time found no equal-scope algorithm; this is a bounded novelty check.

## A. The sublevel ℓ1 bound and ordinary greedy coordinate descent

Use exactly the normalized affine problem and convex \(G,R\), \(a=z^*\), from base §§1–2. In particular for every promised instance, the exact initialization gives \(G(0)-G(a)\le8m\), the global Euclidean gradient Lipschitz constant is \(L=3\), and the actual optimum has \(\sum |a_i|^q\le C_pm\), \(q=p/(p-1)\) with \(\alpha=2-q\in[0,1)\). Inequality (6) in the base proof gives the true Hessian lower bound
\[
 \nabla^2G(z)\succeq \mu_p\operatorname{diag}((1+|z_i|)^{-\alpha}). \tag{A1}
\]
Every point in \(G(z)\le G(0)\) satisfies \(\sum |z_i|^q\le C_pm\). This follows by integrating (A1) from a to z, since \(R(a)=0\), and the scalar integral lower
\[
 G(z)-G(a)\ge\frac{\mu_p}{2}\sum_i\frac{(z_i-a_i)^2}{(1+|z_i|+|a_i|)^\alpha}.
\]
On coordinates \(|z_i|\ge 2|a_i|+2\), the summand controls \(|z_i|^q\) up to a fixed constant; on the complement use (4) of the base. No randomness is required for this sublevel property.

For any current sublevel point z set \(s_i=1+|z_i|+|a_i|\). Jensen/Hölder gives \(\sum s_i^q\le C_pm\) and hence \(\sum s_i^\alpha\le C_pm\) (for \(\alpha=0\) the latter sum is m). Now integrate the same Hessian bound along the reverse segment **from z to a**, retaining its true gradient at z:
\[
 \begin{split}
 \Delta_G&:=G(z)-G(a)\\
 &\le R(z)^T(z-a)-\frac{\mu_p}{2}\sum_i\frac{(z_i-a_i)^2}{s_i^\alpha}\\
 &\le\frac{1}{2\mu_p}\sum_i s_i^\alpha R_i(z)^2
 \le C_pm\|R(z)\|_\infty^2 . \tag{A2}
 \end{split}
\]
The middle step is completion of the square in each actual coordinate. Equivalently (on this sublevel versus the optimum) the weighted quadratic curvature controls the squared ℓ1 distance divided by \(C_pm\), by Cauchy–Schwarz. This is the new regime allowing ordinary greedy coordinate descent despite the much weaker smallest Euclidean curvature.

Choose an index maximizing \(|R_i(z)|\) with deterministic least-index tie-break, and update \(z_i\leftarrow z_i-R_i/L\). Global smoothness guarantees \(G(z')-G(z)\le-R_i^2/(2L)\), preserving the sublevel. By (A2) its true objective gap contracts by \(1-c_p/m\) in every step. Unlike the mirror-potential proof, this argument does not require the comparator a, its coordinate scales s, any sampling law, or evaluation of the scalar conjugate objective during implementation.

## B. The actual scalar implementation and physical promise oracle

Use base §3's bisection (each inverse root approximated in absolute error \(\eta=c'_p m^{-C'_p}\), with sufficiently large fixed exponent/small coefficient), maintain the same physical projector action \(u=(I-P)z\), and compute the actual approximate array \(\widetilde R=2u+2\widetilde x-2x_0\). Its coordinate errors are at most \(2\eta\). At each step choose an index attaining \(M=\max_i|\widetilde R_i|\). If \(M\le4\eta\), stop, because \(\|R\|_\infty\le6\eta\) and (A2) gives the true promise-case gap \(O_p(m\eta^2)\). Otherwise choose that index and make the literal update
\[
       z_i'=z_i-\widetilde R_i/(2L). \tag{B1}
\]
Then \(\widetilde R_i R_i\ge M^2/2\) and \(\|R\|_\infty\le(3/2)M\). Smoothness gives a *true* decrease of at least \(M^2/(8L)\ge \|R\|_\infty^2/(18L)\). Thus every nonterminal update maintains \(G(z)\le G(0)\), and on the promise contracts the gap by \(1-c_p/m\).

Exactly as in base §3, a cap on the actual observed \(\sum |z_i|^q\), \(\sum \widetilde R_i^2\) and individual coordinate magnitudes at appropriate \(C_pm\) or its displayed polynomial envelope prevents any excessive work on wrong guesses; they never fire if promised. The observed gradient norm bound follows from true smoothness and \(\|\widetilde R-R\|_\infty\le2\eta\). No mirror weights need to be maintained. Use at most \(T=C_pm\log(2m)\) iterations. On the promise either the early-stop bound or geometric contraction from \(8m\) makes \(\Delta_G\le c_p m^{-\alpha/q}\), with the constant sufficiently small to give \(\|z-a\|\le1\) by the integrated lower bound and actual coordinate mass. For incorrect guesses the same finite cap applies, and no small-gap conclusion is asserted.

Each step scans the full gradient and uses just one original projector column update, updating just one scalar inverse. Thus its work is \(O_p(m+\log(2m))\); setup and all scalar bisections are unchanged. The final physical repair \(\widehat x=(I-P)\widetilde x+x_0,\ \widehat v=S^{-1}\widehat x\) is exactly feasible. By the same Minkowski estimate of base §3, on the promise its actual \(F(\widehat v)\le K_pm\). Use precisely the same literal acceptance threshold, rejecting any other returned vector. This is now a **guaranteed deterministic** oracle on every promised auxiliary instance, and a capped sound oracle on all other calls.

## C. Deterministic full refinement, both exponents, and certificate

In base §4 make exactly one greedy oracle call for each dyadic guess (remove all independent repeats and probability calculations). Whenever \(J(x)-J_*>\delta J_*\), the proof there supplies a valid promised guess. Section B necessarily accepts a good feasible direction, so the best actual update decreases the excess by the same uniform constant fraction. Below the threshold the algorithm never increases the objective. Run the stated fixed \(O_p(\log(m/\delta))\) epochs, and obtain \(J(x)\le(1+\delta)J_*\) deterministically. No induction now has a conditional failure event.

The entire p<2 dual affine transfer of base §5 applies verbatim, but its q-regression subroutine is deterministic. The final actual row-space witness test (15) remains a literal verification; the internal polynomial tightening in ε/m now ensures it passes on every valid input, using the same fixed constants. If the original system is inconsistent, use the exact rank check. If its true optimum is zero, return zero after the exact constraint test as before. There is no repetition of complete trials.

The total worst-case cost is one constant-p logarithmic number of capped normalized residual solves per epoch, each a single exact \(m^{\omega+o(1)}\) projector setup and \(O_p(m^2\log(2m))\) greedy nonlinear work. Together with the leading exact rank reduction and final physical verification, the work is \(m^{\omega+o(1)}\operatorname{polylog}(m/\epsilon)\). It specializes to deterministic \(m^{9/4+o(1)}\operatorname{polylog}(m/\epsilon)\) under the named November 2026 theorem. The direct original 2019/2022 iterative-inverse analyses and ordinary historical Gauss–Southwell method are duly credited; the new sublevel curvature and convex reflection eliminate all need for dynamic inverse maintenance, random coordinate choice or the coefficient-conditioning assumptions of the strongest prior analysis.
