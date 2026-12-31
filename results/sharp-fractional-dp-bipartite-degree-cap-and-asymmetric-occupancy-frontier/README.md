# Sharp finite-side correction to fractional DP-coloring, and the full two-sided occupancy tradeoff

**Status:** Standalone candidate theorem; purely finite abstract graph theory. No numerical solver, implementation, or measured hardware claim. Proof is self-contained apart from standard elementary product-measure inequalities, whose needed forms are explained below. The accompanying exact controls check the literal probabilistic identities and the quantifiers on finite covers; they do not replace the asymptotic proof.

## 1. Statement

Let \(d\ge2,\ m\ge1\) be integers, and let \(\mathcal G_{d,m}\) consist of all finite simple bipartite graphs with specified parts \(A,B\), satisfying \(\deg_G(u)\le m\) for \(u\in A\), and \(\deg_G(v)\le d\) for \(v\in B\). The complete bipartite graph \(K_{d,m}\), with its \(d\)-vertex side designated \(A\), belongs to this family; the order of the caps is important.

We use the usual DP-cover convention: an \(a\)-fold cover has \(a\) colors in a fiber \(L(v)\) at each vertex; along a graph edge, conflicts between its two fibers form a matching. For a fractional coloring, internal conflicts within a fiber are ignored (a quasi-independent set in the cover). Thus an \((a,b)\)-DP-coloring selects \(b\) colors from **every** fiber and no cross-edge conflict. The graph is \((a,b)\)-DP-colorable if *every* such cover admits these selections, and
\[
  \chi_{\rm DP}^{*}(G)=\inf\{a/b:\ G\text{ is }(a,b)\text{-DP-colorable}\}.
\]
It suffices for upper bounds to consider perfect matching conflicts along each edge, as completing a partial matching only imposes additional constraints.

For \(p\in(0,1)\), define the asymmetric occupancy profile \(Q_G(p)\) as the supremum of \(q\in[0,1]\) such that, for every sufficiently large integer \(a\), **every** \(a\)-fold cover of \(G\) has quasi-independent selections with at least \(\lceil pa\rceil\) colors in each \(A\)-fiber and \(\lceil qa\rceil\) in each \(B\)-fiber. This is a strong, eventual-all-fold-sizes profile, not a subsequential infimum. Put
\[
 F_{d,m}(p)=\inf_{G\in\mathcal G_{d,m}} Q_G(p).
\]

**Theorem A (sharp asymmetric profile).** For every \(d,m,p\) in these ranges,
\[
 (1-p)^d+\frac{p^2(1-p)^d}{8d\sqrt m}
 \ \le\ F_{d,m}(p)\ \le\ Q_{K_{d,m}}(p)
 \ \le\ \min\{1,(1-p)^d+2d/\sqrt m\}.
\]
In particular, for each fixed \(d,p\), the strict improvement above the independent-selection baseline is exactly \(\Theta_{d,p}(m^{-1/2})\), both for the worst graph in the entire cap family and for \(K_{d,m}\) itself.

Let \(p_d\in(0,1)\) be the unique root of \(p_d=(1-p_d)^d\), and put \(c_d=2^{-d}/[256d^3(d+1)]\).

**Theorem B (sharp fractional DP frontier).** For all \(d\ge2,m\ge1\),
\[
 \frac1{p_d+2d/\sqrt m}
 \le \chi_{\rm DP}^{*}(K_{d,m})
 \le \sup_{G\in\mathcal G_{d,m}}\chi_{\rm DP}^{*}(G)
 \le \frac1{p_d+c_d/\sqrt m}<\frac1{p_d}.
\]
Both gaps from \(1/p_d\) are, consequently, exactly \(\Theta_d(m^{-1/2})\). The lower bound is nonvacuously asymptotic; small \(m\) may instead use the elementary lower bound \(2\) for graphs with an edge. In particular, no finite complete bipartite graph \(K_{d,m}\) with \(d\ge2\) attains \(1/p_d\), even though the limit as \(m\to\infty\) equals that value. We do not settle whether some other graph has an irrational fractional DP-chromatic number, nor an exact leading constant or a sharp joint limit with growing \(d\).

## 2. A local correlated selection lemma

Write \(v=p(1-p)\) and \(\lambda=v/2\). For any integer \(r\ge1\), let \(X_1,\dots,X_r\) be independent Bernoulli-\(p\) variables, \(S=\sum_iX_i\), and \(\sigma(t)=\operatorname{sgn}(t)\), with \(\sigma(0)=0\). Define
\[
 f_r(S)=p+\lambda\bigl(\sigma(S-rp)-\mathbb E\sigma(S-rp)\bigr).
\]
For \(r=0\) put \(f_0=p\). Let \(Y\) be a Bernoulli variable of conditional mean \(f_r(S)\), using fresh independent private randomness. Then \(0\le f_r\le1\), \(f_r\) is nondecreasing, \(\mathbb EY=p\), and for every seed index \(i\) with \(r\ge1\),
\[
  \operatorname{Cov}(X_i,Y)=\frac{\lambda}{r}\mathbb E|S-rp|
       \ \ge\ \frac{p^2(1-p)^2}{4\sqrt r}.                 \tag{1}
\]
Indeed \(|f_r-p|\le2\lambda=v\le\min(p,1-p)\); the mean and monotonicity are immediate. For \(W=S-rp\), exchangeability gives
\[
 \sum_i\mathbb E[(X_i-p)f_r(S)]
 =\lambda\mathbb E[W\sigma(W)]=\lambda\mathbb E|W|.
\]
The centered Bernoulli fourth moment is at most \(v\), hence
\(\mathbb EW^2=rv,\ \mathbb EW^4\le rv+3r^2v^2\).
Hölder, applied to \(|W|^{2/3}|W|^{4/3}\), gives
\[
 \mathbb E|W|\ge\frac{(rv)^{3/2}}{\sqrt{rv+3r^2v^2}}
 =\frac{\sqrt r\,v}{\sqrt{1/r+3v}}
 \ge\frac{\sqrt r\,v}{2},
\]
using \(v\le1/4\). This proves (1).

In particular, the probability of both not selected is
\((1-p)^2+\operatorname{Cov}(X_i,Y)\). This uniform positive covariance holds for every distinct seed in the follower's local neighborhood, even if a particular seed is shared with the follower through many right-side fibers. Counting distinct seeds, not multiplicities, is necessary.

## 3. Upper guarantee for every actual cover

Fix an arbitrary graph in \(\mathcal G_{d,m}\) and an arbitrary full \(a\)-fold cover. Let \(J\) be the simple auxiliary graph whose vertices are the individual colors in \(A\)-fibers, two distinct colors being adjacent when some color in a \(B\)-fiber conflicts with both. This is an existence proof on abstract finite graphs. Each \(A\)-color is matched to at most \(m\) distinct \(B\)-colors, and each such \(B\)-color has at most \(d-1\) other \(A\)-neighbors. Consequently
\[
  \Delta(J)\le D=(d-1)m.
\]

Independently for every \(A\)-color \(x\), flip a fair type bit: seed or follower. Give each seed an independent Bernoulli-\(p\) selection variable. For a follower \(y\), count the distinct seed neighbors of \(y\) in \(J\), calling their number \(r_y\), and select \(y\) with conditional probability \(f_{r_y}(S_y)\) from Section 2, using an independent private uniform variable for each follower. This selects only \(A\)-colors; there are no cross-conflicts within this side. Conditional on the entire type assignment, **every** \(A\)-color is selected with marginal probability \(p\), including isolated followers.

For a fixed \(B\)-color \(z\), let \(t=\deg_G(v_z)\le d\), where \(v_z\) is its base vertex. Since the edge matchings are perfect, \(z\) has exactly \(t\) distinct \(A\)-color neighbors. Declare \(z\) available precisely when none is selected. Conditional on the type assignment, every \(A\)-selection indicator is an increasing function of independent seed bits and independent private follower uniforms (reverse the order of the latter coordinates so a larger value favors selection). The complement events are decreasing functions of this product probability space. Therefore, for any family of these events, the probability of their intersection is at least the product of their individual probabilities. This elementary Harris inequality follows by induction on independent coordinates: for one coordinate, covariance of monotone functions of the same direction is nonnegative by the independent-copy difference identity; conditioning on the last coordinate and applying induction proves the multi-coordinate statement. Repeated application gives the multiple-event version. It applies also with the intersection of two decreasing events taken as a single event.

When \(t\ge2\), the probability (over types) that this neighborhood contains both a seed and a follower is \(1-2^{1-t}\ge1/2\). For any such type assignment choose one seed and one follower in it. They are adjacent in \(J\); the seed belongs to the follower's \(r_y\ge1\) distinct seeds, with \(r_y\le D\). By (1) their joint nonselection probability exceeds \((1-p)^2\) by at least \(v^2/(4\sqrt D)\). Use Harris on this pair event and the other \(t-2\) complement events. On unmixed type assignments use Harris on all \(t\) complement events. Averaging over types gives
\[
 \Pr(z\ {\rm available})\ge
 (1-p)^t+(1-p)^{t-2}\frac{v^2}{8\sqrt D}
 \ge(1-p)^d+\frac{p^2(1-p)^d}{8d\sqrt m}.       \tag{2}
\]
For \(t=1\), the availability is \(1-p\), greater than \((1-p)^d\) by at least \(p(1-p)\); for \(t=0\) it is one, with at least the same gap. Both gaps dominate the correction in (2). Thus the displayed lower bound holds for every \(B\)-color, no matter how the cover's matchings overlap.

For clarity, the conditional **type** assignment is fixed only for the correlation proof, not for the final existence argument. We next concentrate under the full, unconditional, independent per-color primitive blocks (type bit, possible seed bit, private follower uniform). A left selection at \(x\) depends only on blocks in its closed \(J\)-neighborhood, at most \(D+1\) blocks. A right availability indicator depends on at most \(d(D+1)\) blocks. Any block influences at most \(D+1\) distinct left selections and \(m(D+1)\) distinct right availability indicators across all fibers. Hence each left selection is independent of every left selection outside a set of at most \((D+1)^2\) indicators (including itself); each right availability indicator is independent of every right availability indicator outside a set of at most \(dm(D+1)^2\) indicators, including itself. These dependency counts are uniform over all full covers and all \(a\), even though the cover changes with \(a\). As indicators have variance and absolute covariance at most one, every fiber count has variance at most \(aK\), with \(K=dm(D+1)^2\). Its expectation is at least \(pa\) on the left and the right-hand side of (2) times \(a\) on the right.

Let \(p_{\rm target}\in(0,1)\) and \(q_{\rm target}<(1-p_{\rm target})^d+p_{\rm target}^2(1-p_{\rm target})^d/(8d\sqrt m)\). Use the preceding construction with \(p>p_{\rm target}\) sufficiently close to \(p_{\rm target}\) so that both expectation fractions still exceed their targets by at least a common \(\eta>0\). The existence of such \(p\) follows by continuity. If \(a\ge 2/\eta\) and \(a>8|V(G)|K/\eta^2\), Chebyshev and a union bound show positive probability that every fiber count simultaneously reaches its integer ceiling target: each failed fiber has deviation at least \(\eta a/2\), giving probability at most \(4K/(\eta^2 a)\). Retain exactly the required number in each fiber (including only available right colors); there are no left-right conflicts. This proves the claimed lower bound on \(Q_G\) in Theorem A, uniformly for **every** sufficiently large \(a\) and every \(a\)-fold cover of the fixed graph \(G\). No independence of different right indicators or different vertex counts was assumed.

## 4. Lower guarantee obstruction, including every finite fold size

Take \(G=K_{d,m}\). For every integer \(a\ge1\) choose a random full cover by using independent uniform bijections of the \(a\) labels for each of its \(dm\) graph edges. Fix an integer \(b\in[1,a]\) and a particular tuple of exactly \(b\) selected labels in each of the \(d\) left fibers. Write \(s=b/a\). In any one right fiber, let \(U\) count labels unmatched to those selected left labels. The \(d\) conflict images are independent uniformly random \(b\)-subsets of that right fiber, whence \(\mathbb EU=a(1-s)^d\).

Expose each of the \(d\) permutations in this fiber sequentially, one image at a time. At each reveal, the conditional subdistributions corresponding to two possible next images couple by swapping those images in the as-yet-unrevealed positions. This transposition changes \(U\) by at most one: it changes only membership in the conflict image of that permutation at those two labels, and when one enters and the other leaves the conflict set the total available count changes by \(-1,0,\) or \(1\). Hence the conditional expectation of \(U\), as a function of the next reveal, ranges over an interval of length at most one; its mean lies in that interval. Each Doob martingale increment has absolute value at most one. There are at most \(da\) reveals. The standard bounded-increment exponential argument gives
\[
 \Pr(U-\mathbb EU\ge a\epsilon)\le\exp[-a\epsilon^2/(2d)]       \tag{3}
\]
for \(\epsilon>0\). For completeness, a zero-mean variable \(Z\in[-1,1]\) satisfies \(\mathbb E e^{tZ}\le\cosh t\le e^{t^2/2}\) by the chord inequality and the elementary power series. Apply this conditionally to each increment, multiply by iterated conditioning, and optimize the exponential Markov bound.

For the asymmetric profile, fix any \(p\in(0,1)\), set \(b=\lceil pa\rceil\), so \(s\ge p\), and suppose \(q\ge(1-p)^d+2d/\sqrt m\) with \(q\le1\). The event that this left tuple allows at least \(\lceil qa\rceil\) colors in any given right fiber requires \(U\ge qa\), giving (3) with \(\epsilon\ge2d/\sqrt m\). For the fixed tuple, events in the \(m\) right fibers are independent by construction. The probability all succeed is at most \(\exp(-2da)\). The number of all possible left tuples is \({a\choose b}^d\le2^{da}\). A union bound gives probability at most \(2^{da}\exp(-2da)<1\) that any tuple succeeds. Hence there exists a full cover where no such selections are possible, for **every** \(a\ge1\). Selections of more than \(b\) on the left cannot help, since throwing away extra labels only increases availability. The upper bound in Theorem A follows; if the displayed threshold exceeds one it is simply vacuous, and \(Q\le1\) takes over.

The symmetric fractional lower must control the infimum over *all* successful \((a,b)\), not just eventually large \(a\). For any pair with \(s=b/a\ge p_d+2d/\sqrt m\), we have \(s-(1-s)^d\ge s-p_d\), because \(s\ge p_d\) and \((1-s)^d\le p_d\). Apply (3) with \(\epsilon=s-(1-s)^d\) and repeat the same union bound. There exists an \(a\)-fold cover with no \((a,b)\) coloring for every such pair, with no small-\(a\) exception. Thus every successful ratio \(a/b\) exceeds \(1/(p_d+2d/\sqrt m)\) if the threshold is at most one; the stated non-strict infimum lower follows. If \(p_d+2d/\sqrt m>1\), that bound follows from \(\chi_{\rm DP}^{*}\ge1\).

## 5. Symmetric frontier and finite strictness

The positive root is unique by strict monotonicity, and \(1/(2d)\le p_d<2/5\): Bernoulli's elementary inequality gives \((1-1/(2d))^d\ge1/2\), while \((1-2/5)^d\le9/25<2/5\). For \(p\in[1/(2d),1/2]\), the additive correction in (2) is at least \(\kappa_d/\sqrt m\) where \(\kappa_d=2^{-d}/(32d^3)\), directly from \(p^2\ge1/(4d^2)\), \(1-p\ge1/2\).

Take \(u=p_d+\kappa_d/[4(d+1)\sqrt m]\), so \(u\in[1/(2d),1/2]\) and
\[
 (1-u)^d+\kappa_d/\sqrt m-u
 \ge \kappa_d/\sqrt m-(d+1)(u-p_d)
 =3\kappa_d/(4\sqrt m)>0.
\]
Here the derivative of \(p-(1-p)^d\) is at most \(d+1\) on \([0,1]\). The strict target \(p'=p_d+\kappa_d/[8(d+1)\sqrt m]=p_d+c_d/\sqrt m\) is smaller than \(u\). Use Section 3 with seed/follower parameter \(u\), so left and right expectations both exceed \(p'\) by a positive constant, uniformly in cover and fold size. The same concentration shows that for all sufficiently large \(a\) every cover has an \((a,\lceil p'a\rceil)\) coloring. Consequently every graph in the cap family has \(\chi_{\rm DP}^*(G)\le1/p'\). The proof did not require the infimum defining fractional DP-coloring to be attained.

Combining with Section 4 proves Theorem B. In particular,
\[
 \frac1{p_d}-\frac1{p_d+c_d/\sqrt m}
 \ge c_d/\sqrt m,\qquad
 \frac1{p_d}-\frac1{p_d+2d/\sqrt m}\le 8d^3/\sqrt m.
\]
The first uses \(p_d(p_d+c_d/\sqrt m)\le1\); the second \(p_d\ge1/(2d)\). These inequalities apply to both the supremum and \(K_{d,m}\). The root \(1/p_d\) is not attained by any finite member of the cap family for that \(d\), including all finite \(m\) in the named sequence.

## 6. Primary prior-art comparison

- Daniel Dominik, Hemanshu Kaul and Jeffrey A. Mudrock, [A Note on Fractional DP-Coloring of Graphs](https://arxiv.org/pdf/1910.03416v4), revised May 24, 2024, published Discrete Mathematics 347 (2024), 114123 ([DOI](https://doi.org/10.1016/j.disc.2024.114123)). Theorem 6 / Corollary 7 establish the independent-selection upper bound \(1/p_d\) on \(K_{d,m}\); Theorem 10 gives a lower bound for \(K_{2,m}\) above 2 but not the claimed limit. Page 6, Question 11, asks whether the limit is \(1/p_d\) as \(m\to\infty\), and asks immediately afterwards whether equality is possible for any finite \(m\) and \(d\ge2\). Theorem B answers the first yes, with sharp rate and a uniform all-graphs degree-cap theorem, and the second no. Our lower uses elementary independent random covers (related to their Theorem 10), sharpened by uniform bounded-difference concentration for all left tuples and all \(a,b,d\). Our upper's distinct seed/follower local synchronization and conditional product-measure argument is the new ingredient producing the sharp inverse-square-root correction uniformly for arbitrary overlapping matchings. Theorem A adds all asymmetric occupancies at once.
- Daniel Dominik and Jeffrey A. Mudrock, [Fractional Strict Degeneracy of Graphs](https://arxiv.org/pdf/2604.13212v2), May 1, 2026: Theorem 9 bounds \(\chi_{\rm DP}^*(K_{d,m})\) by \(d+1-d/m\) for \(2\le d\le m\), using a fractional strict-degeneracy invariant. This is sometimes stronger for small \(m\), but does not locate the limit or its correction for fixed \(d\), and does not settle the earlier Q11. We do not claim to improve that finite bound uniformly.
- Anton Bernshteyn, Alexandr Kostochka and Xuding Zhu, [Fractional DP-Colorings of Sparse Graphs](https://arxiv.org/abs/1801.07307) (2020), and Abhishek Dhawan, Huy Nguyen and Rohan A. Rathi, [Fractional DP-colorings of d-degenerate locally sparse graphs](https://arxiv.org/pdf/2609.10978v2) (September 11, 2026), Theorems 1.11–1.13 of the latter: sharp leading-order \(d/\log d\) for growing degeneracy \(d\) in bipartite graphs, and locally sparse generalizations. Those results do not give the present fixed-\(d\), finite-opposite-degree quantitative profile. We credit their independent asymptotic and lower-bound methods. Direct targeted current arXiv, Hexagon, and GitHub searches through Dec 31, 2026 found no equal-scope answer; not a claim of exhaustive bibliographic certainty.

No claim of a sharp leading constant in \(m^{-1/2}\), optimal all-parameter dependence when \(d\) and \(p\) vary, rationality/irrationality in general, or measured computing improvement.
