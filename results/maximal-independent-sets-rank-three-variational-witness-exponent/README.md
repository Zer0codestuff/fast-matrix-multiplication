# A nearly sharp exponential bound for maximal independent sets of rank-three hypergraphs

## Result and scope

**Theorem 1.** Every finite hypergraph on \(n\) vertices in which each edge has size at most three has at most
\[
  (159313/100000)^n = 1.59313^n
\]
inclusion-maximal independent sets. In particular this applies to all ordinary 3-uniform hypergraphs. Edges may overlap arbitrarily; no degree, connectedness, linearity or codegree assumption is needed.

This is a vertex-count extremal bound, not an enumeration algorithm or a measured performance result. For 3-uniform hypergraphs, disjoint complete 3-uniform hypergraphs on five vertices give the classical Tomescu lower bound \(10^{n/5}\) for \(5\mid n\), with base about \(1.584893\). The exact extremal problem remains open here.

The proof below controls the probability of **each** maximal independent set under a common uniform-priority rule. Section 5 shows this particular route is nearly exhausted: there is a concrete simple 3-uniform hypergraph with a maximal set whose probability is less than \(1.593^{-n}\). Thus the sharp universal exponent for the worst individual probability under this rule lies in a base interval of width \(0.00013\).

**Comparators.** Lonc and Truszczyński, *On the number of minimal transversals in 3-uniform hypergraphs*, Discrete Mathematics 308 (2008), [doi:10.1016/j.disc.2007.07.024](https://doi.org/10.1016/j.disc.2007.07.024), give the direct combinatorial upper base about 1.6702. Barát, Gerbner and Halfpap, *On the number of A-transversals in hypergraphs*, Periodica Mathematica Hungarica 89 (2024), [doi:10.1007/s10998-024-00586-1](https://doi.org/10.1007/s10998-024-00586-1), explicitly ask for the maximum ordinary 3-uniform count (attributed to Palmer) and recall these endpoints; their alternative strong independence problem is different. A stronger implied asymptotic upper base is 1.6627 from Gaspers and Lee, [*Exact Algorithms via Multivariate Subroutines*, ICALP 2017, Theorem 17](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2017.69): a bound \(O(1.6627^n)\) on the time to output minimal transversals of a rank-three hypergraph implies the same bound on their number, and complementation identifies them with maximal independent sets. Taking arbitrarily many disjoint copies of a fixed hypergraph removes the fixed multiplicative constant in this count bound. Thus we compare against 1.6627 as well as against the direct 2008 extremal bound. The new base removes about 89% of the linear base gap between 1.6627 and \(10^{1/5}\), not 89% of computation time.

Current primary search, 30 December 2026: searches of arXiv, GitHub, and December 2026 Hexagon did not identify an equal or stronger unrestricted vertex-count bound. Chen Zha's 16 December [*Two independent-set spectra of hypergraphs*, 2612.02931v1](https://hexagonmath.org/2612.02931v1) is relevant: the accessible primary abstract explicitly measures its normalized maximal-set count by the **number of edges**, and focuses on connected systems with bounded codegrees, ordinal positions and related sharp edge-size counts. That is not the unrestricted vertex-count question treated here. Its full text was not accessible in the search session, so no claim is made about every ancillary result in that manuscript. The comparison is scoped to the accessible primary statements. Published smaller bounds on restricted classes, such as tripartite 3-uniform hypergraphs, are not upper bounds for the present unrestricted class.

## 1. A common priority measure and witness pairs

Give the vertices independent uniform random labels in [0,1]; consider them in increasing label order, retaining a vertex exactly when it can be added without completing an edge. This defines a single probability distribution on maximal independent sets, only used as a counting partition. Every rejected vertex has an edge contained in the retained prefix plus itself, so the final independent set is maximal.

Fix any maximal independent set \(S\), with \(s=|S|\). For each \(w\notin S\), choose once and for all one edge contained in \(S\cup\{w\}\) that contains \(w\). Its other vertices form a witness set \(W_w\subset S\) of size 0, 1, or 2. Such an edge exists by maximality. If every member of every \(W_w\) precedes its own \(w\), the retained set equals S: induct over the label order, noting that S is independent and that each outsider under this event is rejected using its selected edge. The converse is not needed.

Write \(Y_i=1-\mathrm{label}(i)\). Conditional on labels of S, the outside labels are independent, and the witness event has probability
\[
  P = \int_{[0,1]^s}
       \prod_{w:|W_w|=2}\min(Y_{a_w},Y_{b_w})
       \prod_{w:|W_w|=1}Y_{a_w}\,dY .
  \tag{1}
\]
Empty witnesses contribute 1. Parallel pairs and repeated unary factors are allowed, as outsiders have separate labels. Let \(t_2,t_1,t_0\) count the three witness sizes, so \(s+t_2+t_1+t_0=n\).

If \(s=0\), the event has probability 1 (every outsider must have an empty witness). If the input contains an empty edge, there are no independent sets and the theorem is trivial. Below assume \(s>0\).

## 2. A rigorous pair-marginal lower bound for (1)

We use the log-supermodular partition inequality, with an explicit finite-chain passage to avoid endpoint conventions for continuous potentials. This is established theory, not a new inference procedure. For the finite case see Nicholas Ruozzi, [*The Bethe Partition Function of Log-supermodular Graphical Models*, NeurIPS 2012](https://arxiv.org/abs/1202.6035), and [AISTATS 2017](https://proceedings.mlr.press/v54/ruozzi17a.html), [official full text](https://proceedings.mlr.press/v54/ruozzi17a/ruozzi17a.pdf), Theorem 2.2, Theorem 3.3 and Appendix B.1 including the finite distributive lattice extension. The continuous Corollary 3.4 is the corresponding attractive-model lower bound.

In the finite setting each variable is on a common finite chain. Let the unary and pair factors be strictly positive and log-supermodular. A pair factor \(k\) satisfies this if \(k(a,c)k(b,d)\ge k(a,d)k(b,c)\) for \(a\le b,c\le d\). For any locally consistent probability masses \(m_i,m_e\) (the two marginals of \(m_e\) are the incident variable masses), the log of the sum of the factor product is at least
\[
 \sum_i H(m_i)-\sum_e I(m_e)
 +\sum_e\mathbb E_{m_e}\log k_e
 +\sum_j\mathbb E_{m_{i(j)}}\log f_j .
 \tag{2}
\]
Here \(H\) is Shannon entropy with natural logarithms and \(I(m_e)=H(m_i)+H(m_{i'})-H(m_e)\). Unary factors \(f_j\) are arbitrary positive functions; multiple unary factors may be combined.

For precision about the finite-chain version: the graph-cover expression of the Bethe partition function (Vontobel, cited as Theorem 2.2 in Ruozzi 2017) says it equals the limit superior of the \(M\)-th roots of average partition sums over \(M\)-covers of the factor graph. Every cover's factor product is log-supermodular; sorting the \(M\) variable copies separately by their chain values increases the product at each pair factor by the defining rearrangement inequality, and preserves each unary product. The log-supermodular correlation inequality in Ruozzi's Appendix B.1, applied over the finite chain (a distributive lattice, explicitly covered in the paragraph following B.1), therefore bounds each cover sum by the \(M\)-th power of the base sum. Hence the Bethe partition function is no larger than the true sum. Evaluating its local-marginal variational objective at the specified masses gives (2). The factor graph has one distinct factor node per pair occurrence, so this also proves (2) for parallel pairs. Isolates cause no difficulty.

Use \(K(y,z)=\min(y,z)\). The kernel \(K_\epsilon=K+\epsilon\) is log-supermodular for every \(\epsilon>0\): if \(a\le b\), the ratio \((\min(b,z)+\epsilon)/(\min(a,z)+\epsilon)\) is nondecreasing in z. Also replace each unary \(y\) by \(y+\epsilon\). Partition [0,1] into \(L\) equal intervals, evaluate factors at their midpoints, and multiply the finite sum by \(L^{-s}\). It converges to the regularized integral.

Take any bounded continuous probability densities \(\mu\) on [0,1] and \(\nu\) on [0,1]^2 with both marginals \(\mu\). Give every variable the actual cell masses of \(\mu\), and every pair the joint cell masses of \(\nu\). These satisfy local marginalization exactly. Uniform convergence of the cell-average densities and continuity of \(x\log x\) at zero imply \(H(m_i)-\log L\to h(\mu)\), \(H(m_e)-2\log L\to h(\nu)\), with \(h\) denoting differential entropy. The log factors for fixed positive epsilon are bounded continuous and their discrete energies converge. Subtracting \(s\log L\) in (2) and taking \(L\to\infty\) gives the desired bound for the regularized integral. Finally epsilon decreases to zero. For our chosen densities below all log energies are absolutely integrable (the densities are bounded and \(\int_0^1|\log y|\,dy<\infty\), and likewise for \(\log\min(y,z)\)). Dominated convergence applies to the log energies and the original integrals. Therefore (1) satisfies
\[
 \log P \ge s h(\mu) - t_2\big(I(\nu)-\mathbb E_\nu\log K\big)
                       + t_1 \mathbb E_\mu\log y,
 \qquad I(\nu)=2h(\mu)-h(\nu).
 \tag{3}
\]
No independent identically distributed assumption about endpoint values under the density \(\nu\) is made. Local consistency suffices for (2).

## 3. A matched-marginal trial family

Fix \(d=5883/2000\). More generally, for any real \(d>1\) set
\[
 I_d=\int_0^1(1-u^d)^{-1/2}\,du,
 \qquad
 y=\frac{1}{I_d}\int_0^{p(y)}(1-u^d)^{-1/2}\,du .
\]
This defines a continuous increasing function \(p:[0,1]\to[0,1]\). Direct differentiation gives
\[
 p'(y)=I_d\sqrt{1-p(y)^d},\quad
 p''(y)=-\alpha p(y)^{d-1},\quad
 \alpha=dI_d^2/2,
 \quad p(0)=0,\ p(1)=1,\ p'(1)=0 .
\]
The Green kernel for \(-d^2/dy^2\) with value zero at 0 and derivative zero at 1 is exactly \(\min(y,z)\): differentiate the integral split at z=y twice, then use the boundary values and uniqueness of the affine homogeneous solution. Thus
\[
 p(y)=\alpha\int_0^1 K(y,z)p(z)^{d-1}\,dz .
 \tag{4}
\]

Put \(Z_v=\int_0^1p(y)^d\,dy\) and \(Z_e=\iint K(y,z)p(y)^{d-1}p(z)^{d-1}\,dy\,dz\). Equation (4) gives \(Z_e=Z_v/\alpha\). The following are genuine densities with the required matching marginals:
\[
 \mu(y)=p(y)^d/Z_v,\qquad
 \nu(y,z)=K(y,z)p(y)^{d-1}p(z)^{d-1}/Z_e.
 \tag{5}
\]
Indeed integrating \(\nu\) in z using (4) gives \(\mu(y)\), and symmetry gives the second marginal. They are bounded and continuous, including at the endpoints. Under the change \(v=p(y)^d\), the normalization and log moment are beta integrals. With \(r=1/d\),
\[
 I_d=r B(r,1/2),\quad
 Z_v=\frac{B(r+1,1/2)}{B(r,1/2)}=\frac{2}{d+2},\quad
 D=-d\mathbb E_\mu\log p
   =\psi(r+3/2)-\psi(r+1)
   =2\int_0^1\frac{z^{2r+1}}{1+z}\,dz .
 \tag{6}
\]
Here the beta ratio follows by integration by parts. The log moment uses differentiation of the beta integral and the identity \(\psi(b)-\psi(a)=\int_0^1(t^{a-1}-t^{b-1})/(1-t)\,dt\) for \(b>a>0\), which follows by the geometric series and the usual logarithmic derivative of Euler's gamma product; then put \(t=z^2\), \(a=r+1,b=r+3/2\). The logarithms in (5) are well defined off the boundary of measure zero; their density-weighted integrals are finite.

Compute the two cost coefficients:
\[
 \begin{split}
 A&=-h(\mu)=-D-\log Z_v,\\
 B_*&=I(\nu)-\mathbb E_\nu\log K
      =2D/d+\log(\alpha Z_v).
 \end{split}
 \tag{7}
\]
For the second identity, subtract \(\log K\) from \(\log(\nu/(\mu\otimes\mu))\); the result is \(-\log p(y)-\log p(z)+2\log Z_v-\log Z_e\). This explains why the unknown graph's degree sequence drops out of the estimate. Also \(-\mathbb E_\mu\log y\le B_*\), since \(-\log K(y,z)\ge-\log y\) and mutual information is nonnegative.

For the specified rational d, Section 4 certifies \(A,B_*<\log(159313/100000)\). Consequently from (3)
\[
 \Pr(\text{retained set}=S)\ge P\ge
 \exp(-sA-(t_2+t_1)B_*)\ge (159313/100000)^{-n}.
\]
All maximal sets use the *same* label law, even though their selected witnesses vary. Their output events are disjoint, hence summing probabilities proves Theorem 1.

## 4. Exact certification of the constant

Let \(r=2000/5883\), \(c=159313/100000\). The only numerical comparisons required are \(A,B_*<\log c\). No floating-point argument is used.

Splitting the beta integral at 1/2 and using the binomial series yields
\[
 B(r,1/2)=
 2^{-r}\sum_{k\ge0}\frac{(1/2)_k}{k!}\frac{2^{-k}}{r+k}
 +2^{-1/2}\sum_{k\ge0}\frac{(1-r)_k}{k!}\frac{2^{-k}}{1/2+k}.
\]
Both rising-factorial coefficients lie in [0,1], so each sum after terms \(k=0,\ldots,M-1\) has tail at most \(2^{1-M}/M\). Bound each rational root \(2^{-a/b}\) on a dyadic mesh \(2^{-64}\mathbb Z\) by checking the integer inequality \(2^a j^b\le (2^{64})^b\) and its failure for \(j+1\).

For D, the identity \(1/(1+z)=\frac12\sum_{k\ge0}((1-z)/2)^k\) gives
\[
 D=\sum_{k\ge0}2^{-k} B(2r+2,k+1).
\]
The first term is \(1/(2r+2)\); consecutive terms have ratio \((k+1)/(2(2r+3+k))\). Each ratio is less than 1/2, so the omitted tail is no more than twice the first omitted term. For logs of any positive rational x use
\[
 \log x=2\sum_{j=0}^{M-1}\frac{u^{2j+1}}{2j+1}+R,
 \quad u=(x-1)/(x+1),
 \quad |R|\le\frac{2|u|^{2M+1}}{(2M+1)(1-u^2)}.
\]
Use \(M=64\) throughout, round intermediate rational intervals outward to dyadics, and propagate monotone endpoints. The exact accompanying fixture checks both strict inequalities. For orientation only, \(A\approx0.4656943641\), \(B_*\approx0.4656925645\).

## 5. A nearly matching obstruction to the individual-probability method

Let G be any simple graph on a core of s vertices and add one fresh vertex \(w_e\) for each edge \(e=\{u,v\}\) of G. The hypergraph has exactly the triples \(\{u,v,w_e\}\), one per edge. The core S is a maximal independent set. Its witnesses are unique. In this example the event in Section 1 is **necessary** as well as sufficient for the retained set to equal S: if some outsider is visited before either endpoint, it cannot complete its sole edge using the already retained subset of S and would itself be retained.

One can evaluate its probability exactly by partitioning the integration box into the \(s!\) ordered regions. On a region \(y_{\sigma(1)}\le\cdots\le y_{\sigma(s)}\), let \(d_j\) be the number of edge factors assigned to their earlier endpoint \(\sigma(j)\). The integrand on the region is \(\prod_j y_{\sigma(j)}^{d_j}\). Successive integration starting at the smallest coordinate gives
\[
 P(G)=\sum_{\sigma\in\mathrm{Sym}(s)}
             \prod_{j=1}^s\frac{1}{j+\sum_{i=1}^{j}d_i}.
 \tag{8}
\]
Unary factors could be included by assigning them to their sole endpoint. This is an exact finite integral identity.

Taking G to be \(K_{3,3}\) gives a 15-vertex simple 3-uniform hypergraph and an exact rational \(P(G)\) with
\[
 P(G)(1593/1000)^{15}<1 .
\]
The fixture below certifies this strict rational inequality using (8) and independently counts the linear extensions of the literal 15-vertex witness precedence relation, out of \(15!\) equally likely total orders. Disjoint copies repeat the same strict per-vertex probability gap. In the smaller example \(G=K_4\), (8) gives \(P(G)=1/105<1/100\) on ten total vertices, already contradicting a hypothetical per-set priority lower bound of \(10^{-n/5}\).

These are obstructions to certifying the Tomescu count through a worst-individual-probability bound for *this* common uniform priority law, not counterexamples to Tomescu's extremal bound. A different law or a method that uses the distribution across all maximal sets can potentially improve further.

## 6. Reproduction

The companion exact fixture uses only Python's standard-library integer and Fraction arithmetic. It certifies the scalar strict bounds from Section 4, the fixed K4 and K3,3 region probabilities and independent finite precedence counts, and small finite controls of the witness partition, integral formula (including repeated and unary factors), and count inequality. These are finite checks of the proof's identities, not an analysis or implementation of a general enumeration procedure. The universal claim rests on the proof above.

Run shasum -a 256 -c SHA256SUMS and bash replay.sh from this directory. The latter requires byte-identical regenerated evidence.
