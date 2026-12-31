# A two-log improvement for the Hall-ratio gap, with the exact geometric-family scale

**Independent research checkpoint, 31 December 2026.** Pure finite abstract simple graph extremal theory. No graph optimizer, construction/sampling software, model inference, hardware timing, or implementation claim. The unrestricted matching upper bound remains open.

## 1. Statement and prior-art gate

For a nonempty finite graph (G), write $\rho(G)=\max_{\varnothing\ne X\subseteq V(G)}|X|/\alpha(G[X])$. Define its fractional chromatic number by the equivalent weighted independent-set characterization
$$
\chi_f(G)=\sup_{w\ge0, w\ne0}\frac{\sum_vw(v)}{\max_{I\text{ independent}}\sum_{v\in I}w(v)}.
$$
Let $g(n)=\max_{|V(G)|=n}\chi_f(G)/\rho(G)$.

**Theorem.** For all sufficiently large integers (n),
$$
g(n)=\Omega\left(\frac{\log n}{\log\log n}\right).
$$
In fact the same explicit abstract independent-edge probability family simultaneously satisfies, with probability tending to one,
$$
\chi_f(G)=\Theta(\log |V(G)|),\qquad
\rho(G)=\Theta(\log\log |V(G)|).
$$
Thus its ratio has the asserted exact order: the remaining logarithmic loss is real **for this family**, not just a weakness in the Hall upper estimate.

The unrestricted general upper bound remains $O(\log n)$. This result does not prove a global matching upper bound or settle the tiny-Hall-constant quantitative frontier.

The primary baseline is Raphael Steiner, [Fractional chromatic number vs. Hall ratio, arXiv:2411.16465v1](https://arxiv.org/html/2411.16465v1), Problem 1.2 and Theorem 1.3, published in *Combinatorica* 45:37 (2025), DOI [10.1007/s00493-025-00164-0](https://doi.org/10.1007/s00493-025-00164-0). This gives $\chi_f\ge c\log n/\log\log n$, $\rho\le C(\log\log n)^2$ and therefore $g(n)=\Omega(\log n/(\log\log n)^3)$ in a geometric bank construction with edge intensity $1/\min(|B_i|,|B_j|)$. We credit the geometric bank idea and its dyadic distance grouping in Lemma 3.1/Claim 3.2. The new proof simultaneously (i) changes the edge law to a distance-sensitive polynomial, (ii) establishes pairwise expansion with a summable profile, (iii) uniformly controls actual induced sizes instead of charging the entire outside subset size to every individual group, and (iv) proves a matching Hall lower in the same model by a nested equal-cardinality witness at exponentially separated bank indices. In particular the improvement is a factor $\Omega((\log\log n)^2)$ in the known universal lower bound, not a new global log exponent.

The current later primary [Davies–Hatzel–Yepremyan, arXiv:2612.18967v1, Dec 11 2026](https://arxiv.org/html/2612.18967v1), Theorem 1, proves arbitrarily large fractional chromatic number with Hall ratio $2+\varepsilon$ and arbitrary fixed girth. Its quantitative Remark gives a fixed-$\varepsilon$ lower $(\log\log n)^{\Omega(\varepsilon)}$, incomparable to the present growing-Hall family. It uses much faster bank-size separation and an auxiliary graph to control odd cycles. The present theorem does not claim that tiny-Hall frontier. Current [Dhawan, arXiv:2603.17730v4](https://arxiv.org/abs/2603.17730) addresses degeneracy/local sparsity bounds, not this extremal gap. [Bitonti–Illingworth–Noohi–Tan, arXiv:2610.20562](https://arxiv.org/abs/2610.20562) proves the minimum Hall-ratio separation for uniform hypergraphs; different setting. Searches through Dec 31 using arXiv, recent primary titles, GitHub/Hexagon and exact expressions for the gap found no equal quantitative upper/lower frontier for this family or the new all-order universal lower. This is a conservative current novelty screen, not proof no unpublished equivalent exists.

## 2. Family and sharp fractional chromatic number

Fix the integer base (R=2^{64}). For integer $K\to\infty$, put (s_0=R^K) and partition the vertex set into (K) independent banks (B_i) ($0\le i<K$) of integer size (N_i=s_0R^i). For any pair of vertices in (B_i,B_j), (i<j), the edge exists independently with probability
$$
p_{ij}=\frac{100(j-i+1)^4}{N_i}.
\tag{1}
$$
For all sufficiently large (K) these are valid probabilities, and the graph order $N=\sum_iN_i$ satisfies $\log N=\Theta(K)$. The model is used only as a finite product measure in an existence proof.

For an integer distance $\ell\ge1$ set
$$
\delta_\ell=(\ell+1)^{-2},\quad c_\ell=100(\ell+1)^4.
$$
The following pairwise event holds simultaneously for all distinct banks with probability (1-o(1)): no edge-free pair of subsets has densities at least $\delta_\ell$ in the two banks at distance $\ell$. Indeed, write $\delta=\delta_{j-i}$, $m_i=\lceil\delta N_i\rceil,m_j=\lceil\delta N_j\rceil$. A forbidden pair of these exact sizes has probability $(1-p_{ij})^{m_im_j}\le e^{-p_{ij}m_im_j}$. The union bound and usual binomial coefficient estimate give probability at most
$$
\begin{aligned}
&\exp\{m_i\log(eN_i/m_i)+m_j\log(eN_j/m_j)-p_{ij}m_im_j\}\
&\le\exp\{ m_j[2(1+2\log(\ell+1))-100(\ell+1)^2]\}
\le e^{-50N_j}.
\end{aligned}
$$
Here $m_i\le m_j$, $p_{ij}m_i\ge100(\ell+1)^2$ and $2(1+2\log x)\le50x^2$ for $x\ge2$ (use $\log x\le x-1$); larger subsets contain the certified sizes. The sum of the failure bounds over (<K^2) pairs is (o(1)).

In any independent set let $a_i=|I\cap B_i|/N_i$, and take an index (u) maximizing (a_i). For $i\ne u$, $a_i\ge \delta_{|i-u|}$ would imply both $a_i,a_u\ge\delta_{|i-u|}$, impossible. Therefore
$$
\sum_i a_i\le1+2\sum_{\ell\ge1}(\ell+1)^{-2}\le3
\tag{2}
$$
using the integral bound $\sum_{m\ge2}m^{-2}\le\int_1^\infty x^{-2}dx=1$. With weight (1/N_i) per vertex in bank (i), the total weight is (K) and independent weight at most 3. Hence $\chi_f(G)\ge K/3$. The reverse bound $\chi_f(G)\le K$ follows since each bank is independent (for every weighting the largest bank weight is at least total divided by (K)). Thus $\chi_f(G)=\Theta(K)$ with high probability.

## 3. Uniform Hall upper with actual induced-size charges

We prove with high probability all of the following finite statements. For every $i\in[0,K-1]$ and every $d=2^j\le K-1-i$, let
$$
L(i,d)=\bigcup_{h=i+d}^{\min(i+2d-1,K-1)}B_h.
$$
Every subset $X\subseteq L(i,d)$ of positive size $x\le2N_i$ has fewer than (5x) edges.

Put (M=|L(i,d)|) and (A=N_{i+d}). Its (d) or fewer consecutive bank sizes have ratio (R), so $M\le2AR^d$, $x/A\le2R^{-d}$, and every internal edge has probability at most (100d^4/A). For each $x$ the event has probability (zero if there are fewer than (5x) possible edges) at most
$$
\begin{aligned}
\binom{M}{x}\binom{\binom{x}{2}}{5x}(100d^4/A)^{5x}
&\le\left[\frac{eM}{x}\left(\frac{e x}{10}\frac{100d^4}{A}\right)^5\right]^x\
&\le[6\cdot30^5 d^{20} R^d(x/A)^4]^x
\le R^{-2dx}.
\end{aligned}
\tag{3}
$$
For the last step use $96\cdot30^5<2^{32}$, $d^{20}\le2^{20d}$, and (R=2^{64}), so $96\cdot30^5d^{20}\le R^d$. There are at most (K^2) choices of (i,d). Summing (3) over (x>K) gives (o(1)).

For the remaining $1\le x\le K$, use instead $M\le2R^{2K}$, $A\ge R^K$, $d\le K$ in the same union bound before the last estimates. Its base is at most $6\cdot30^5 K^{25}R^{-3K}\le R^{-2K}$, since $6\cdot30^5<2^{28}$, $K\le2^K$. The sum over these at most (K^3) choices also tends to zero. This proves the claimed simultaneous statement. In particular no (x)-bank subset is charged for all of a larger outside subset.

Fix any nonempty (H=G[S]) on (s=|S|) vertices and take the least index (i) with $N_i\ge s/2$; it exists since (N<2N_{K-1}). If (i>0), the previous banks have total size at most $N_{i-1}/(1-1/R)<s/(2(1-1/R))\le2s/3$. For (i=0) none are discarded. Hence at least (s/3) vertices lie in (B_i) and later banks. Partition those remaining banks into (B_i) itself and (L(i,d)) for dyadic $d=1,2,4,\ldots$ in range. There are at most $1+\lceil\log_2 K\rceil$ groups. The largest intersection with (S) has $x\ge s/[3(1+\lceil\log_2 K\rceil)]$; also $x\le s\le2N_i$. If its group is (B_i) it is independent. Otherwise it has fewer than (5x) internal edges by (3). The standard independence bound $\alpha(F)\ge v(F)^2/(v(F)+2e(F))$ gives independence at least (x/11) (by averaging reciprocal degree-plus-one in a uniform ordering and Cauchy–Schwarz). Therefore
$$
\rho(G)\le33(1+\lceil\log_2 K\rceil).
\tag{4}
$$

## 4. Matching Hall lower in the *same* family: nested equal-size witness

This is a finite conditional product-measure argument, not an algorithm for producing or selecting graph data. Set (Q=2^{24}), (J_a=Q^{a+1}) and take all indices $a=0,\ldots,t-1$ for which $J_a\le K-1$; $t=\Theta(\log K)$ for large (K). Write (s=s_0). We show with high probability that there exist sets $A_a\subseteq B_{J_a}$ each of exactly (s) vertices with the **same summable pairwise expansion rule by (a)-distance** as in Section 2, despite their equal sizes.

Take any fixed (s)-subset $A_0$ of the first indicated bank. Suppose sets through (a-1) have been identified using only previously exposed edges of their own earlier banks. For any vertex in (B_{J_a}) and each (b<a), the degree into (A_b) has binomial distribution $\operatorname{Bin}(s,p_{J_b,J_a})$; these variables are independent across (b) and across the current bank's vertices conditional on the past. Call the row admissible if all these degrees are at least (c_{a-b}=100(a-b+1)^4). These thresholds are at most (s/2) for sufficiently large (K).

A simple lower bound on a binomial upper tail suffices here even when its mean is large. For $h\le s/2$, split the (s) Bernoulli coordinates into (h) disjoint groups of size $\lfloor s/h\rfloor\ge s/(2h)$, ignoring a remainder. The probability each group has at least one success is
$$
\ge\left[\tfrac12\min(1,sp/(2h))\right]^h
$$
by $1-(1-p)^u\ge1-e^{-pu}\ge\tfrac12\min(1,pu)$. This event implies at least (h) successes. In (1), $sp_{J_b,J_a}\ge R^{-J_b}$; applying the bound with (h=c_{a-b}) gives conditional admissibility probability at least
$$
\prod_{b<a}(4c_{a-b})^{-c_{a-b}}R^{-c_{a-b}J_b}\ge R^{-J_a/2}.
\tag{5}
$$
Here are explicit uniform constant guards for this final inequality. Since $\ell+1\le2^\ell$, $c_\ell\le2^7 2^{4\ell}$, so
$$
\sum_{\ell\ge1}c_\ell/Q^\ell\le 128/(2^{20}-1)<1/4.
$$
Further $\log_R(4c_\ell)\le(9+4\ell)/64\le2^\ell$, and hence for $a\ge1$
$$
\sum_{\ell=1}^a c_\ell\log_R(4c_\ell)\le256\,2^{5a}\le Q^{a+1}/4=J_a/4.
$$
Using $J_{a-\ell}=J_a/Q^\ell$ proves (5).

The number of admissible rows has binomial mean $\mu\ge sR^{J_a/2}\ge2s$. Its variance is at most $\mu$, so Chebyshev gives probability of fewer than (s) at most $4/\mu\le4/(sR^{J_a/2})$, uniformly conditional on successful prior stages. The sum over (a<t) tends to zero. On the success event use the first (s) admissible vertices in any fixed ordering merely as a mathematical representative (A_a).

We must control the actual conditional edge law, since this witness is not a uniformly sampled subset of the bank. Conditional on the entire current vector of admissibility indicators, the individual accepted rows have independent contents with their respective original distributions conditioned on admissibility. This follows directly by factoring the product probability over rows; the indicator vector and its count event impose no further condition on contents of accepted rows. For each accepted row and each (b<a), given its degree into (A_b) the set of its neighbors there is uniform of that degree, by equal probabilities for all coordinates. Admissibility requires only the separate degree lower bounds and these counts are independent across previous banks conditional on the past. All representative indices are determined by the indicators; thus the (s) selected rows retain this conditional independence.

Fix (b<a), put $\ell=a-b$, $m=\lceil\delta_\ell s\rceil$. For specified $X\subseteq A_a,Y\subseteq A_b$ both of size (m), conditional probability of an edge-free pair is at most
$$
(1-m/s)^{c_\ell m}\le e^{-c_\ell m^2/s}.
$$
Indeed a uniformly positioned degree-(d) neighborhood avoids (Y) with probability $\binom{s-m}{d}/\binom sd\le(1-m/s)^d\le(1-m/s)^{c_\ell}$ (including the case (d>s-m) of zero probability), and rows are conditionally independent. The union bound over the two subsets, using $m\ge\delta_\ell s$, gives
$$
\binom sm^2 e^{-c_\ell m^2/s}\le\exp\{m[2(1+2\log(\ell+1))-100(\ell+1)^2]\}\le e^{-50s}.
\tag{6}
$$
This bound holds on every successful stage with every feasible conditioning on earlier history and current indicators; no assumption of independence between later stage events is necessary. A union bound over (<t^2) pairs and the prior availability failures proves that the equal-size witness exists with high probability. Its independent sets have $\sum_a|I\cap A_a|/s\le3$ by the same maximum-profile argument (2), and therefore at most (3s) vertices. Its induced order is (ts), yielding
$$
\rho(G)\ge t/3=\Omega(\log K).
\tag{7}
$$
Together (4) and (7) are the sharp Hall order of this family. Unlike a method limitation based only on relaxed inequalities, (7) certifies an actual induced graph witnessing that the residual factor cannot be removed inside this model.

## 5. All integer orders

The high-probability statements in Sections 2–4 hold simultaneously by union bounds. Thus for every sufficiently large (K) there is a graph of the asserted family with both sharp orders and ratio $\Theta(K/\log K)$. The order is
$$
N_K=R^K(R^K-1)/(R-1).
$$
For any sufficiently large (n), choose the largest (K) with $N_K\le n$. Since (N_{K+1}/N_K) is bounded by an absolute constant, $K=\Theta(\log n)$. Add (n-N_K) isolated vertices. Both parameters stay the same: for any induced subset isolated vertices only move the ratio toward 1; for any nonnegative weighting their total weight adds to both the maximum independent weight and overall weight, so cannot increase the fractional chromatic ratio beyond the old maximum, and zero weights show no decrease. This proves the all-orders theorem.

## 6. Reproduction

The bundled `verify.py` is an exact finite arithmetic companion. It checks the explicit uniform constant budgets, finite binomial-block and hypergeometric inequalities used above, ceiling/density guards, and the exact law of first-success representative rows under indicator conditioning on small product spaces. It does not construct random graphs or execute any selection algorithm on inputs. These finite checks support the proof, not replace its limiting reasoning. Run:

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py | cmp - evidence.json
```

All finite arithmetic is integer or `fractions.Fraction`; no floating-point measurements or external libraries are required.
