# Exact square-root-width matrix multiplication with log-work power 3/7

**For ordinary multiplication of an $N$ by $N$ matrix by an $N$ by $\lfloor\sqrt N\rfloor$ matrix, there is an exact integer split circuit of total work**
$$
             N^2\exp\!\left(O\!\left((\log N)^{3/7}
                  (\log\log(3N))^{C}\right)\right)
$$
**for an absolute $C$**. It uses only ordered scalar products and additions and subtractions, even when integer scalings are charged by addition chains. In particular it works over every field, every associative ring, and for an arbitrary biadditive entry operation on abelian groups. Cyclically relabeling the three split coefficient maps puts the thin dimension in the middle if desired. This improves the $15/31$ exact log-work power in the existing result and the $3/5$ power in the December 16 primary manuscript. It is not a new ordinary arithmetic exponent or a leading-constant or $O(N^2)$ theorem.

The new step repairs *both* side imbalance and width deficit after a leading-order seed of almost full area. A returned finite bank enables small deterministic downward shifts of the width ledger at **quadratic area price**. Crucially, every Laurent operation is finished before the first returned-bank operation: all powers of the same pre-cut seed are formed first, the bank is then returned by exact coordinate restrictions, and only one coefficient is extracted after the whole operation. There is no alternating Laurent composition and no cancellation of positive and negative error coefficients across powers.

## 1. Pre-cut seed and its joint probability ledger

All logarithms of physical sizes in Sections 1–3 are binary. Let $b=2^x$ for sufficiently large even integer $x$, put $\ell=\lceil\log_2(x+2)\rceil$, and take a dyadic mesh parameter $r$ between $\sqrt x$ and $2\sqrt x$. We will construct a pre-cut full direct sum $S_b$ of ordinary multiplication packets $M(U,V;k)$ with the first factor the $U$ by $V$ holder. The seed has
$$
      \Phi(t)\Delta_{R_b}=t^e S_b+O(t^{e+1}),
      \qquad
      R_b\le b^2(1+C_0\varepsilon),
      \qquad \log_2\deg \Phi=O(x^{3/2}\ell),                             \tag{1}
$$
where $\Phi$ denotes the tensor product of its three polynomial maps, and the budget can be increased by any fixed multiple of $\varepsilon$ as used in Section 3. The maps are over the cyclotomic charts in Section 4, with fixed coefficient identities over the integers after denominator clearing. Unlike the published terminal cut, all eligible widths remain in $S_b$.

### 1.1 Mesh and local copy mechanism

Use the paired $X,I$ decreases, $I\in\{Y,Z\}$, of Uznański Appendix D, with $a_X=L$ and the other nominal sum minus one $L$ at pair boundaries. On each pair with fraction $t_0=h/L$, its duration is $a=-\log_2(1-t_0)$ and the two independent reset coins have probabilities $A=t_0/(2-t_0)$ and $B=t_0/2$. Coin tosses on skipped moves are dummies, so the two-coin law is independent of targets. The probability of no reset is $1-t_0$; given a cut, its last reset is first or second with probability exactly $1/2$. The first makes the output $X$; the second makes it a short axis. Under the physical branch allocation, the two log-side gains sum to $a$ on every path. The width gain is $a$ if the interposed state is off $X$ and opposite $I$, and zero otherwise.

Use the adaptive adjacent-pair schedule already proved in the native square-root-width seed: within a dyadic interval of fixed physical $h$, group adjacent pairs into two-pair macros. After the first reset of a macro, choose the short target opposite the current state if off $X$, and a fair short-axis tie choice if on $X$. Choose the other short target in the second pair. This has exactly equal nominal quotas inside each macro. Singletons on the small unit-step tail have a fair tie in the initial list and then a predetermined choice once the list is fixed; reflect that choice along with the rest of the list. Thus both initial short lengths within each root are fixed before the root begins, all decrements are legal, and nominal lengths at dyadic boundaries are independent of the history. In the full mesh regions there are $r$ pairs per interval with $t_0\in[1/(2r),1/r]$, and $r$ is a power of two. Across all roots the final unit-step tails have total duration $O(\ell^2)$.

Use the primary Appendix E geometric list of roots and groups, *without any terminal width or side cut*. Start with $I_0$ native narrow panels of exterior side $2^{d_0}$ and width $\lfloor 2^{\theta_0 d_0}\rfloor$ for the primary fixed $\theta_0>0$, with $d_0=A_0\ell^3$ rounded up. Let $w_0=2x-2d_0$. As long as its remaining integer value $w$ is at least $M_0\ell^3$, use a root of $n=\lfloor w/2\rfloor$ dyadic intervals and then subtract $n$ from $w$. Write $n_*$ for the sum of all root durations; thus $n_*=2x-O(\ell^3)$. After $s$ intervals over all roots take a group of length $\ell+\min(s,n)/(D_0\ell)$, with integer rounding and terminal shortening. There are $q=O(\ell^2)$ groups and $O(\ell)$ roots. For a group of $J$ intervals set $\log_2 H=C_1\ell(J+\ell)+O(1)$ and use $L_X=H/F_0$, $L_Y=L_Z=HF_0$ with dyadic $F_0$ of order $x^{20}$. The constants can be chosen in the order $C_1,D_0,A_0,M_0$, exactly as for the original group ledger.

For each of those groups use the previously audited **localized guarded interval selector** of the native square-root-width proof. Its scope includes this adaptive schedule: it follows the actual deterministic reports, uses the common prefix up to the first discrepancy, and does not assume that future physical reader roles agree. At a first reader mismatch the triangular zero survives or the reader comparison has the positive sign; at the first held mismatch the localized squared affine test has the positive sign; final squared copy-index tests have the same property. Those certificates are combined in positive chronological order, not as a signed hash. Losses of guards and rounding can be taken $O(1/F_0)$ here by polynomial guard factors as in that proof. A group of $s_g$ elementary steps has log degree
$$O(s_g\log x+\log H).$$
The integer weights and the exact selector proof are used unchanged; the construction does not use a sparse-history degree conjecture. The independent physical $a_X$ and nominal short lengths at boundaries of this schedule justify pooling equal states. Group composition uses the usual exponent scale shift preserving the prior leading term, with log degrees adding. Since $\sum s_g=O(rx)$ and $\sum\log H=O(x\ell)$, it gives the degree in (1).

As in Appendix E, reserve H and the dots, reject paths on which any $\mu_i,c_i<H^{-1/4}$, and apply the primary grid rounding. A group has $O(J+\ell)$ actual resets except with probability $O(x^{-10})$ (independent Bernoulli exponential moment, choosing a sufficiently large constant). The same holds for true exchanges, and a reset costs at most $O(\ell)$ bits of negative log probability or multiplicity. Therefore these tests pass with high probability. The prefix lower bounds in Section 1.3 check dot sizes. Every group then adds $(+,+,-)\log_2 F_0+O(F_0^{-1})$ to the three log gains and has normalized copy loss $(1-O(F_0^{-1}))F_0^{-2}$. Put $\Delta=q\log_2F_0=O(\ell^3)$. The largest bundle exponent is at most $n/2$ on the given root: it is $O(C_1\ell^2+C_1n/D_0)$ as in the primary argument. The remaining panels at this root have $w$ unused log bits; at most $n+n/2$ are reserved for the root and a group, and $2\Delta$ for the copy losses. With $M_0$ large their surplus $\Omega(\ell^3)$ makes all copy-floor deficits superpolynomially small in $x$. This is precisely the primary border-return recursion with the above group-local maps. All log sizes stay $O(x)$ and the rounded pooled state count is polynomial in $x$.

### 1.2 Width center with no first-order mesh error

Let $U_i\in\{0,1\}$ be the off-$X$ bit at pair entry. Write $T_*=\sum_i a_i U_i$ for the total pair-entry off duration over all roots. Since pair last-reset labels are fair conditional on a cut, and whether it is first or second is unaffected by any chosen target, conditional on all cuts every noninitial run contributes its duration to $T_*$ with an independent fair bit. All initial runs start on $X$. Their total length $D_{\rm init}$ is $O(\ell^2)$ with failure probability $O(x^{-8})$ by the geometric interval tail, since each dyadic interval has no cut with probability $1/2$. Put
$$Z=\tfrac12\big(T_*-(n_*-D_{\rm init})/2\big).$$
Its ideal marginal law is exactly symmetric about zero, even for an arbitrary deterministic tie list. We show that the full width gain is $n_*/4+Z+O(\ell^2)$ outside a probability $O(x^{-8})$.

In a full macro denote its two widths by $a,a'$, and its entry off bit by $u$. Its first width reward is $a$ iff $u=1$ and the first $A$-coin does not reset. Its second reward is $a'$ iff the first pair's $B$-coin resets and the second pair's $A'$-coin does not: before the first $B$ reset, the state cannot equal the first selected target, and the second target is precisely the other short leg. This identity holds regardless of the initial axis and tie choice. Compare the macro reward to half its contribution to $T_*$. With no resets the difference is $(a-a')u/2=O(t_0^2)$; with any reset it is $O(t_0)$, so its conditional variance is $O(t_0^3)$. Its conditional mean is affine in $u$ with slope $O(t_0^2)$: the comparison's pair-entry occupancy has the same leading coefficient $a u$, and all extra terms have a reset factor or $a'-a=O(t_0^2)$. At $u=1/2$ the bit law is stationary, and the reward mean is
$$ (1-A)a/2+B(1-A')a'=(a+a')/4+O(t_0^3).$$
Here $t'_0=t_0/(1-t_0)$ on the second pair, and Taylor expansion of $a,a'$ shows exact cancellation of the order-$t_0^2$ term. The reference mean is exactly $(a+a')/4$.

Sum over full macros. Their centered differences form a martingale with increments $O(1/r)$ and total conditional variance $O(x/r^2)=O(1)$; bounded-increment Bernstein/Freedman gives an $O(\ell)$ error with failure $O(x^{-9})$. The remaining centered drift is $\sum_i c_i(U_i-1/2)$ at macro entries, $|c_i|=O(t_{0,i}^2)$. Across a macro the conditional mean of $U_{i+1}-1/2$ is $(1-2t_{0,i})(U_i-1/2)$ exactly. Within each full part of a root solve backwards $b_i=c_i+(1-2t_{0,i})b_{i+1}$ with last $b=0$. Then $|b_i|=O(1/r)$ by the geometric telescoping bound $|c_i|\le(C/r)2t_{0,i}$. Summing drift gives a root boundary $O(1/r)$ and martingale increments
$$ b_{i+1}\big(U_{i+1}-\mathbb E[U_{i+1}\mid\mathcal F_i]\big).$$
Their conditional variance again sums to $O(x/r^2)$ because an off-bit change requires a cut. This proves an additional $O(\ell)$ error except with probability $O(x^{-9})$. The deterministic cubic means sum to $O(1)$, and the unit-step tails add at most $O(\ell^2)$ absolute error. This gives the claimed center comparison. Notice that additive errors in this comparison occur **in the width ledger**, not in a polynomial exponent.

### 1.3 Side probability symmetry and legitimate fixed lists

Before fixing the fair tie choices, each side gain has mean half the elapsed duration by $Y/Z$ symmetry and the pathwise sum identity. Width has mean at least a constant times the elapsed time, less $O(\ell)$ per root, by the same macro calculation (including incomplete macros and the short tail). For concentration reveal one dyadic interval at a time in each root. Its reward is bounded by an absolute constant; couple the future using the same two-coin schedule and the same tie choices. A first $A$ reset in the first pair of any subsequent macro synchronizes both states from that macro onward. In each full interval the probability of such a reset is bounded below by an absolute constant independently of previous state. The conditional expectation influence of one exposed interval on all future reward is therefore $O(1)$. The remaining short tail can be bounded deterministically by $O(\ell)$ per root. Azuma and a union bound give all prefix gains $\ge c s-O(\ell^2)$ over $s$ intervals, outside failure $O(x^{-8})$, and deviations of the two log exterior gains at the end bounded by $C\sqrt{x\ell}$. This establishes the promised dot entry hypothesis: $\theta_0d_0+cs-\Delta-O(\ell^2)\ge2\log_2H$ with the above constant choices. The pair-entry occupation time has the same concentration argument, coupling just by the next cut; thus $|Z|\le C\sqrt{x\ell}$ with failure $O(x^{-8})$. Its second moment is $\Theta(x)$: for a lower bound use disjoint triples of intervals in the first root, with cut/no-cut/cut giving linearly many distinct noninitial runs of length at least one with high probability; conditional fair signs give their squared duration as a variance contribution. For an upper bound use the bounded conditional expectation increments for occupation time and the geometric initial runs.

Put $R_{\rm side}=(G_Y-G_Z)/2$. The same side concentration gives $\mathbb E R_{\rm side}^2=O(x)$ under fair tie lists (one may also sum geometric interval covariances). By averaging and Markov, fix one deterministic common tie list, across all histories, for which the bad-path probability is $O(x^{-7})$ and the second moment of the odd integer rounding of $R_{\rm side}$ is $O(x)$. Take its $Y/Z$ reflection on exactly half the initial panels. With a fair choice between these two lists, the entire conceptual law satisfies $R_{\rm side}\leftrightarrow -R_{\rm side}$ at fixed $Z$. The marginal law and variance of $Z$ do not depend on the tie list. Reject failures (in a reflection-invariant way) and the side and width proxy tails. It costs $O(x^{-7})$ valid ideal mass. Deterministic equalization can be done by enumerating the finite two-coin and tie histories. The required probability weights are rational, and integer thresholds on sums or halves of base-two log-ratios can be tested by integer powers and comparisons. We do not condition the width symmetry on passing; we use the negligible difference in moments caused by deleting failure mass.

This completes the seed ledger. The original narrow panel supplier contributes $(1+2^{-\Omega(d_0)})I_0 2^{2d_0}$ scalar slots, and $I_0$ can be chosen for area $(1+B_0\varepsilon)b^2$ with harmless integer rounding. The area formula gives
$$
 \log_2 U,\,\log_2 V = x-\Lambda\ \pm R_{\rm side}+O(1),\qquad
 \Lambda=(2x-2d_0-n_*)/2-\Delta=\Theta(\ell^3),
 \qquad \log_2 k=x/2+Z+O(\ell^3).                                       \tag{2}
$$
The product of the two sides is the same on every ideal path, up to multiplicative $1+O(q/F_0)$, not merely up to the coarser error in (2). The area loss through the copy ledger is $O(x^{-6})$ relative to the starting area, after the above tests, guard and floor budgets. Its reflection symmetry can be kept exactly by using mirrored physical maps on the two halves. These statements give (1).


## 2. Dividing the packets and a tilted two-dimensional return

Let $\gamma\ge0$ be a desired excess normalized width, with $\gamma\le x^{-1/2}\ell^{-3}$. Put $K=2^{\lceil x/2+\gamma x\rceil}$, choose a large absolute $D_1$ and define
$$
     d=\lceil\gamma x\rceil+D_1\ell^3,\qquad
     \varepsilon=(d+1)^2/x .
$$
Thus $\varepsilon=O(\gamma^2 x+\ell^6/x)$, and $\varepsilon\ell\to0$. Use odd integer rounding toward zero on the two conceptual quantities of (2). Denote the rounded side by $u$, the rounded $Z$ by $z$, and the final width grade by $v=z-d$. After the tests, each packet can be divided into near-full-area tiles of exact shape
$$
        M(2^{x-D+u},\;2^{x-D-u};\;K2^v),\qquad D=D_2\ell^3,              \tag{3}
$$
where $D_2$ is a sufficiently large absolute constant, and $D$ is rounded up. Both exterior lengths of (3) are at least a factor $2^{\ell^3}$ smaller than the corresponding side in (2), and at most a factor $2^{O(\ell^3)}$ smaller. Taking the integer number in both directions discards exponentially little area. Give each tile a separate panel interval in the original packet, zero its reader outside the corresponding contraction block, and select only the corresponding output rows in that panel interval. This is an exact independent tiling under the ordinary coefficient identity. Its width cost is division by the number of tiles, with log loss $O(\ell^3)$; by choosing $D_1$ after $D_2$, condition (2) ensures the retained width is at least $K2^v$. All three powers in (3) have nonnegative exponents for large $x$ on the tested paths. In particular a highly imbalanced exterior may be much longer than $b$; it is not wrongly cropped to the eventual $b$ side.

Here is the count interpretation with pooled states. Track a virtual ideal law of the unrounded ancestor labels $(u,z)$ and the rounded destination states. When a physical state has fewer copies than the ideal probability estimate, propagate only the available lower subdistribution, proportionally across continuations of that state. Its total lost mass is bounded by the same normalized floor-loss recursion as in the primary border-return estimate; it does not depend on the number of virtual histories. At the end, in each physical state assign whole packets to each virtual grade by flooring the resulting fractional available counts. There are polynomially many states and grade pairs. A packet's exterior area is $b^2 2^{-2\Lambda}(1+O(q/F_0))$ by the **product** part of (2), so losing polynomially many whole packets costs $2^{-\Omega(\ell^3)}$ relative to the starting area. Its available number of tiles (3) is at least $\lfloor(1-x^{-10})2^{2(D-\Lambda)}\rfloor$ uniformly in grade, by the exterior floor bounds, taking $F_0$ sufficiently large. Use just this common number per retained packet. Pair all state and grade rounding decisions with their mirrors. Thus the exact resulting counts $n_{uv}$ have total $n$ and the law $p_{uv}=n_{uv}/n$ satisfies, for suitable absolute constants,
$$
\begin{gathered}
 n\ge (1+B_1\varepsilon)2^{2D},\qquad p_{uv}=p_{-u,v},\\
 |\mathbb E(v+d)|=o(1),\qquad
 c x\le\mathbb E v^2\le Cx,\qquad \mathbb E u^2\le Cx,\qquad
 \max(|u|,|v|)\le M_1=C\sqrt{x\ell}+d .
                                                                            \tag{4}
\end{gathered}
$$
Here $B_1$ can be chosen arbitrarily large constant by the initial $B_0$. To see the first moment assertion, the reference width proxy is exactly symmetric and odd rounding preserves zero mean. The lost mass $O(x^{-6})$ times the maximum unfiltered magnitude $O(x)$ is $o(1)$, as is the terminal rounding loss. Its second moment is $\Theta(x)$ and the same lost mass times $O(x^2)$ is $o(1)$; shifting by $d=o(\sqrt x)$ does not change the order. The side moment follows from the fixed lists. Reflection is exact at fixed width; independence of the two grades is not assumed.

### 2.1 A one-sided tilt costing only quadratic area

Let $H=\lceil C_H\sqrt{x/\varepsilon}\rceil$, $\phi=\pi/(H+1)$, and $f_i=\sin(i\phi)$ on $1\le i\le H$, zero outside. For large $x$, both grade shifts are at most $H/4$ since $\varepsilon\ell\to0$. Where shifted arguments fall outside $[1,H]$, the zero-extended sine is **at least** its unclamped value throughout the possible shifted range. A product of two such inequalities is not valid in general; we instead condition and clamp one coordinate at a time.

For a fixed width grade $v$ with positive mass, define $a_v=\mathbb E[\cos(\phi u)\mid v]$. It is positive and bounded below by an absolute constant. Conditional side symmetry in (4) and the one-dimensional sine addition formula give
$$
          \mathbb E[f_{i-u}\mid v]\ \ge\ f_i a_v .
$$
Take the width potential $g_j=e^{\vartheta j}\sin(\phi j)$ on $1\le j\le H$, zero outside. Choose $\vartheta$ to solve
$$
           B(\vartheta)=\mathbb E[a_v e^{-\vartheta v}\sin(\phi v)]=0 .
$$
This has a solution with
$$|\vartheta|\le C\big((d+1)/x+\phi^2 M_1\big),\qquad |\vartheta| H=O(1).
$$
Indeed $|B(0)|\le C\phi(d+1)+C\phi^3 M_1 x$ by (4), $|\sin z-z|\le |z|^3/6$, and $|1-a_v|\le(\phi^2/2)\mathbb E[u^2\mid v]$. On the displayed candidate interval $\vartheta M_1=o(1)$ and $-\partial_\vartheta B(\vartheta)=\mathbb E[a_v e^{-\vartheta v}v\sin(\phi v)]\ge c'\phi x$ using (4) and $\phi M_1<\pi/4$. The intermediate value theorem applies after increasing the interval constant. The same moment bounds yield
$$
 A(\vartheta)=\mathbb E[a_v e^{-\vartheta v}\cos(\phi v)]\ \ge\ 1-C_2\varepsilon .
$$
For this last estimate use $e^{-\vartheta v}\ge1-\vartheta v$, bounded $e^{|\vartheta| M_1}$, the cosine losses $O(\phi^2)\mathbb E(u^2+v^2)$, and $|\vartheta|\,|\mathbb Ev|=O(\varepsilon)$. Clamping width now gives $\mathbb E[a_v g_{j-v}]\ge A(\vartheta)g_j$ because the undesired cosine term vanishes by the equation $B=0$. Since $g$ is nonnegative, the first clamp can be multiplied by it before averaging. Therefore
$$
             \mathbb E[f_{i-u}g_{j-v}]
                      \ge (1-C_2\varepsilon)f_i g_j
                 \quad(1\le i,j\le H).                                   \tag{5}
$$
This is where a **downward shift of order $\ell^3+\gamma x$** costs only $O((\ell^6+\gamma^2 x^2)/x)$ relative area. There is no need to match individual width atoms after a one-sided crop, which would generally lose order $\ell^3/\sqrt x$ instead.

Choose positive integers $C_{ij}$ within two units of $A_* f_i g_j$ on the square, with $A_*\ge C_3 H^2/\varepsilon$, and zero outside. Both sines are at least $2/(H+1)$ on the square, and $e^{\vartheta j}$ is bounded above and below by constants. By taking $B_1$ large after $C_2$, (4)–(5) and rounding imply
$$
              \sum_{u,v}n_{uv}C_{i-u,j-v}
                                 \ge 2^{2D} C_{ij}\qquad(1\le i,j\le H).  \tag{6}
$$
For example the rounding error is at most $2n+2\cdot2^{2D}$ and the main margin is at least $c \varepsilon 2^{2D} A_*/H^2$. The integer weights can be found with certified rational enclosures: evaluate the sine and exp functions by series with explicit errors, bisect the bracket using the uniform lower derivative bound, and approximate each product to precision $o(1/A_*)$. Interval bisection need not resolve an exact zero, as an enclosing small enough interval suffices. After rounding, check (6) by exact integer arithmetic before using the return. The margin in the proof guarantees this check passes. All weights used by the final wrapper are integers, not real scale factors.

### 2.2 Exact returned bank

Let $\mathcal D$ be the full direct sum with $C_{ij}$ copies of
$$                         M(2^{i-1},2^{H-i};2^{j-1}).$$
Its largest physical dimension and its naive coefficient size have logarithm $O(H+\log(1/\varepsilon))$, hence $O(x)$ here (indeed $H=O(x/\ell^3)$). A tile (3) of grade $(u,v)$ multiplied by a bank item $(i-u,j-v)$ gives an ordinary rectangle of width $K2^{j-1}$ whose two exterior sides are, respectively, exactly $2^{-D}$ times those of $M(b,b;K)\otimes M(2^{i-1},2^{H-i};2^{j-1})$. The identities are literal powers of two, including negative *grade shifts* but no nonintegral dimensions. Split the target exterior into $2^D$ by $2^D$ tiles, use one distinct source item for each, copy the right blocks when required, and sum over contraction tiles. Equation (6) supplies all items independently; all leftover contributions can be zeroed. Thus by exact integer maps
$$                       S_b\otimes\mathcal D
                     \longrightarrow M(b,b;K)\otimes\mathcal D .          \tag{7}$$
There is no degeneration parameter in (7). Its coordinate implementation respects the order of the scalar product.

## 3. Amortizing the bank, without amortizing its errors

Let $m=\lceil X/x\rceil$, $X=\lceil\log_2N\rceil$. Take **all** $m$ tensor powers of (1) first. Their first nonzero global coefficient is $S_b^{\otimes m}$, in degree $me$; their degree is at most $m$ times the seed tensor degree. Separately telescope (7) through the $m$ \(S_b\) factors using one and the same $\mathcal D$. This is an ordinary exact restriction, with no poles, from $S_b^{\otimes m}\otimes\mathcal D$ to $M(b,b;K)^{\otimes m}\otimes\mathcal D$. Finally restrict $\mathcal D$ to a scalar (one coefficient equal to one). Equivalently apply this fixed restriction to the entire polynomial tensor formed from the $m$ pre-cut seeds, then extract coefficient $me$. Therefore extraction is done only once, at degree with logarithm $O(x^{3/2}\ell+\log m)$. Successive approximation with a catalyst would not in general justify this step; the exactness and separateness of (7) are essential.

For clarity, the compiled large maps do not get applied as dense matrices of size $R_b^m$. At a Fourier evaluation, apply the seed maps on individual tensor indices. Each physical mode of $S_b$ is concise and has size at most $R_b$ by the seed's degenerating flattening bound, as does each target mode of $M(b,b;K)$ in this range. The fixed telescope then acts on one of these indices together with the corresponding $\mathcal D$ mode at a time (reverse the linear order when evaluating an encoder). The size of one such local matrix is at most $R_b\max_i\dim\mathcal D_i$; it is applied to at most $R_b^{m-1}$ fibers. The outer diagonal and the one remaining source bank can be evaluated by $R_b^m$ repetitions of an ordinary rank decomposition of $\mathcal D$ of size $\exp(O(x))$. All the local linear actions, bank operations, padding and logarithmic-depth integer scalings therefore have overhead at most $\exp(O(x^{3/2}\ell+\log m))$ on top of $R_b^m$, with the arithmetic and coefficient details of Section 4.

With (1), the log-work penalty over $N^2$ is then at most
$$
 O\left( x^{3/2}\ell + x+\log m
       + \frac{X\ell^6}{x^2} + \gamma^2X\right).                            \tag{8}
$$
Choose $\gamma=0$, $x$ the even integer closest to $X^{2/7}(\log(3X))^{10/7}$, and pad and crop at $b^m$. This balances the two leading terms at $O(X^{3/7}(\log(3X))^{22/7})$, hence the advertised exponent (a slightly higher absolute integer logarithm power is harmless). A finite initial range is treated by ordinary exact arithmetic. The same proof gives (8) for the stated small supercritical gaps, but the main statement needs no such gap.

## 4. Native scalar arithmetic and prior comparison

Use the audited ring-native compiler already used for the previous square-root-width formula. For each of the primes 2 and 3, choose a power $L$ of that prime greater than the longest required interpolation and the final polynomial degree. Work in the central free coefficient order $\mathbb Z[\zeta_L]$ localized at that prime. Interpolate each root or group convolution on a **subset** of distinct roots of the needed interpolation length, never padding the individual seed tensor to $L$ products. Differences of distinct roots become units after inverting the chosen prime. At the final coefficient use all $L$ Fourier values and the ordinary coefficient selector. Clear each chart's prime-power denominators, implement extension multiplication on the integral monomial basis, and project coefficient 1. The two charts give integer prime-power multiples of the same bilinear identity; combine them by Bézout. All terminal maps and the bank telescope are integer maps in both charts, so they introduce no denominators. This process preserves the order of the scalar products. The scalar overhead per dense seed evaluation or base extension-coordinate operation is polynomial in $L$, and $\log L=O(x^{3/2}\ell+\log m)$. Addition-chain costs for integer scalings obey the same log-work bound: the evaluated native seed coefficient bit lengths, common power denominators, and their powers through $m$ factors are polynomial in $\exp(O(x^{3/2}\ell+\log m))$ by the audited coefficient-height argument (monic cyclotomic reduction and composition of the finite local maps). The constant integer return maps admit explicit coordinate wiring. Even a dense representation of the terminal maps has polynomial size in $\exp(O(x))$ and bounded coefficient heights; it does not enlarge the stated log bound. All preprocessing needed to choose a seed is bounded by enumeration of the finitely many $2^{O(rx)}$ tie lists and reset histories, their exact type and floor tests, and the certified weight computations of Section 2; this is also within the specified log overhead. The advertised arithmetic model does not assert an optimized bit complexity or a measured speed.

**Dependencies.** Uznański's [December 16 primary TeX](https://raw.githubusercontent.com/izulin/thinmatmul/f0ff8b1c08585df3914ebe0dfd036a4f5131fe49/main.tex) supplies paired physical cuts, the interval subdivision and multi-root copy ledger, and integer narrow panels. The [native square-root-width result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/1d28fe548524aa7b4901da30080415234e665fb3/results/square-root-width-exact) supplies the localized chronological selector, adjacent macro rule, and native extraction mechanics. The [mixed exact 15/31 result](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/9491fb300927fcc6cf35780274643e8c091992b4/results/square-root-width-mixed) is the closest previously verified exact-work comparator. The earlier finite sine-profile width bank for the pre-cut geometric construction is a dependency/precursor, not new here; it did not give an uncatalyzed exact improvement. The new points are the centered-width error control, exact two-coordinate tilted return around a small downward shift, and the one-extraction order of operations giving (8). No improvement to the uncatalyzed leading border-rank constant is asserted.

**Prior gate.** Inspect also [Lee, arXiv:2612.07975](https://arxiv.org/abs/2612.07975), [Pass v2](https://arxiv.org/html/2610.28627v2), [Amanov–van den Berg–Zuiddam](https://arxiv.org/abs/2610.30054), and [SECQUOIA shifted chains](https://github.com/SECQUOIA/finite-extraction-matrix-multiplication/tree/main/manuscript-shifted-chains). [Tunc](https://hexagonmath.org/2612.03138v1) requires a fixed gap below the square-root width; [Majdoddin](https://github.com/Majdoddin/thin-matrix-products-polylog/tree/082f14c681e29546693b88360502d0f8cdd86cb3) gives polylogarithmic overhead at smaller widths in characteristics 2 and 3. Recent arXiv/GitHub/2025–26 comparisons found no matching exact critical work estimate or returned-bank extraction with these budgets. These are comparison statements, not claims that polynomial interpolation, the standard catalytic telescope, the sine addition formula or the published physical split are new.

**Replay.** Run `bash replay.sh` (Python 3 standard library). Exact rational checks cover the conditional macro mean identity, bit contraction, centered drift and variance orders; exact integer checks cover two-coordinate shape-grade tiling/coefficients and extraction-before-exact-return order. The logarithmic exponent and the continuous positivity inequalities are proved above and not inferred from fixtures.
