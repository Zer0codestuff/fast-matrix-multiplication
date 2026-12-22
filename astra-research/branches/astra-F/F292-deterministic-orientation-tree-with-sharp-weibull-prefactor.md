# F292 — Deterministic near-linear schedule search and sharp one-word tails

**Refinement of D791, fixed seed only.** Keep its nonnegative table \(b[x,t]\), transitive physical orientation group, \(m>0\) mean row sum and \(B\) largest atom. Let \(P_L\) be the optimum worst expanded positive coefficient weight at depth \(L\). For \(m>B\), put \(a_{x,t}=b[x,t]/m\). If the maximal normalized row sum is greater than 1, let \(\alpha>1\) be the unique root
\[
 \max_x\sum_t a_{x,t}^\alpha=1.
\]
Then \(P_L=O((L+1)^{1-1/\alpha}m^L)\). If all row sums equal \(m\), every tree has weight \(m^L\). For \(B>m\) we get \(O((L+1)B^L)\), and for \(B=m\) we get \(O((L+1)^2B^L)\). D791 already gave the exact exponential rate \(\max(m,B)\); these are prefactors. **F293 subsequently supersedes this prefactor when \(m>B\)**, not the sharp random-word tail here.

For a **fixed rational** seed with \(r\) products and \(d\) output labels, these prefactors can be achieved by deterministic search using \(O(r^L\operatorname{poly}(L))\) bit operations when \(r>d\) (and \(\max(r,d)^L\operatorname{poly}(L)\) in general). No random trials or data dependence. The factor \(L^{1-1/\alpha}\) is derived from a sharp tail exponent for **one word in the random orientation tree**, not a minimax lower bound over deterministic schedules. On the D791 rational dominating table, \(1.267<\alpha<1.268\); deterministic schedules keep the same exponential 4.470367 rate with \(O((L+1)^{67/317})\) factor, rather than \(O(\sqrt{L+1})\). This is a positive coefficient bound, not an actual runtime/error, best gauge, or lower-rank claim.

## 1. Audit of D791 and matching random-word tail in the subatom case

For any fixed output word \(x\), independent orientation choices at different nodes give the distributional recurrence
\[
 Z_{\ell+1}=\sum_t a_t Z_{\ell,t},\quad Z_0=1
\]
after dividing by \(m^{\ell+1}\) when \(m>B\), with iid child copies and \(a_t=a_{X,t}\) for a uniform row \(X\). Uniformity follows from transitivity; comparison of different words needs no independence. The mean is 1. The D791 upper proof for every \(\beta>\max(m,B)\) and its stated \(Q_{\max}<1\) endpoint hypothesis are correct. A stronger large-\(s\) argument can use **expected** contraction at small \(s\) and a different exponent at large \(s\).

Write \(S=\sum_t a_t\) and \(Q=\sum_t a_t^2\). With \(a_{\max}<1\), \(\mathbb E Q\le a_{\max}\mathbb E S<1\). Choose \(C_0>\operatorname{Var}(S)/(2(1-\mathbb E Q))\); Taylor expansion of the finite expectation gives
\[
 \log\mathbb E e^{s S+C_0s^2 Q}
   =s+[C_0\mathbb E Q+\operatorname{Var}(S)/2]s^2+O(s^3)
   \le s+C_0s^2
\]
on a fixed \(0\le s\le s_0\). Induction using the individual arguments \(sa_t\) in that interval gives \(H_\ell(s)=\log\mathbb E e^{sZ_\ell}\le s+C_0s^2\) there. No maximum row-square bound is needed.

Let \(a_{\min}>0\) be the least positive weight of this finite table. Choose \(C_1\) so \(C_1s^\alpha\) dominates the small-\(s\) bound on the compact interval \([a_{\min}s_0,s_0]\) and the base \(H_0(s)=s\) for \(s\ge s_0\). When \(s\ge s_0\), arguments \(sa_t\) for positive \(a_t\) either fall in that interval or satisfy the large-\(s\) induction hypothesis. Zero weights contribute \(H(0)=0\). Conditional independent-child multiplication and the **pointwise** \(\sum_t a_t^\alpha\le1\) give \(H_\ell(s)\le C_1s^\alpha\) for every \(s\ge s_0\). Markov at optimal large \(s\) implies \(\Pr(Z_\ell\ge u)\le\exp(-cu^\beta)\) for sufficiently large \(u\), \(\beta=\alpha/(\alpha-1)\), uniformly in \(\ell\). Union-bound all \(d^L\) words of the same tree. This also gives \(\mathbb E Z_\ell^k\le(C_2 k^{1-1/\alpha})^k\): for large \(k\) take \(s=k^{1/\alpha}\) in \(u^k\le(k/(es))^ke^{su}\); absorb finite exceptions in the constant.

**Matching power of the standardized random tail.** Fix a row attaining \(\sum a_t^\alpha=1\), which has at least two positive children. Build its deterministic positive branching tree, stopping a path the first time its weight product is \(\le\delta\). If \(\mu_*>0\) is its minimum positive weight, each stopped weight lies in \((\mu_*\delta,\delta]\), their \(\alpha\)-mass sums exactly 1, and frontier size is \(\Theta(\delta^{-\alpha})\). Max stopped depth is \(O(\log(1/\delta))\) since all positive weights \(<1\). The event that the *actual* random tree takes this critical row at all internal nodes costs \((1/d)^{O(\delta^{-\alpha})}\). At the frontier, the descendant normalized masses are independent across frontier nodes and independent of the earlier choices. Their means are 1 and second moments uniformly bounded from the small-\(s\) bound, so each is \(\ge1/2\) with a uniform positive probability by Paley–Zygmund. Force all to be \(\ge1/2\), reducing event probability only by another \(\exp(-O(\delta^{-\alpha}))\). Then \(Z_L\ge(\mu_*/2)\delta^{1-\alpha}\). Hence for \(u\ge u_0\) and \(L\ge c_1\log(2+u)\),
\[
 \exp(-c_2u^\beta)\le\Pr(Z_L\ge u)\le\exp(-c_3u^\beta)
\]
with positive seed-dependent constants. This lower does not give a lower bound for \(P_L\), nor assume independence among output words.

## 2. At the single-atom endpoint

Normalize now by \(B\) for \(B\ge m\); all \(a_t\le1\). Let \(f(s)=\log\mathbb E e^{sS}\). By convexity \(H_\ell(sa_t)\le a_tH_\ell(s)\) since \(H_\ell(0)=0\), so \(H_{\ell+1}(s)\le f(H_\ell(s))\). If \(m<B\), mean \(S<1\), so \(f(s)\le s\) for small \(s\). This provides a uniform small MGF at the endpoint without taking \(\beta>B\), since \(a_t=1\) does not break induction over **depth**. The union bound yields \(O(L+1)\), equivalently \(k\)-th moments \(\le(Ck)^k\).

If \(m=B\), \(f(s)\le s+Cs^2\) by bounded \(S\) of mean 1. At \(s=c/(L+1)\) with \(c>0\) sufficiently small, iterating this upper scalar function at most \(L\) times gives \(H_L(s)\le2s\): assuming \(\le2s\) so far, each increment is at most \(4Cs^2\), and their sum is \(\le s\). The exponential-Markov union bound yields \(O((L+1)^2)\). For \(k=L\) the same estimate gives \(\mathbb E Z_L^k\le(C'(L+1)^2)^k\). If row masses are all equal there is no prefactor, as exact equality propagates.

## 3. Deterministic conditional-expectation on moment tables

Choose an integer \(k=\max(1,L)\) and a normalized scale \(m\) or \(B\) as above. Use the exact nonnegative potential
\[
 \mathcal P=\sum_{x\ \mathrm{word\ of\ length}\ L}\mathbb E[Z_L(x)^k].
\]
The expectation is conditional on the orientation choices already fixed in the search; the remaining choices are originally independent uniform. We never need to compute or condition an exponential MGF exactly. Once all orientations are fixed, the largest normalized weight is at most \(\mathcal P^{1/k}\). The moment bounds of `1–2 and \(d^{L/k}\le d\) yield the stated prefactors by any deterministic assignment not increasing \(\mathcal P\).

At a node \(v\) of remaining height \(h\) keep its conditional moment vector \(M_v^j(x)\), \(0\le j\le k\), for each output suffix \(x\) of length \(h\). Fully unassigned subtree tables depend on \(h\) only, not the suffix, by transitivity and can be precomputed. At any entered subtree \(v\), the global potential is **linear** in its current moment table:
\[
  \mathcal P=\sum_{x,j}\lambda_v(x,j)M_v^j(x)
\]
for a fixed exterior context \(\lambda_v\). No independence among distinct suffix words is claimed: the potential is a sum, and within a word the exterior only multiplies moments of independent sibling subtrees. Initially at the root \(\lambda(x,j)=\mathbf1_{j=k}\).

At \(v\) choose the orientation whose conditional score is smallest. Its average is the unchosen score. After fixing it, recurse on its children in a fixed order. With output row \(x_0\), suffix \(x'\), selected weight \(b_i\) for child \(i\) (here already normalized) and \(Y=\sum_{j\ne i}b_jZ_j(x')\), the context for child \(i\) follows by expanding the \(k\)-th and lower powers:
\[
 \lambda_i(x',j)=\sum_{x_0}\sum_{\ell=j}^k
     \lambda_v(x_0x',\ell){\ell\choose j}b_i^j\,
          \mathbb E[Y^{\ell-j}].
\]
Siblings already visited use their deterministic moments, while later siblings use the unconditional tables; each next child's context is recomputed **after** the previous sibling is fixed. Here all context coefficients are nonnegative. They are formed by repeated binomial moment convolutions of constant many independent rows. The formula proves the potential identity before and after the child's recursion; lowering its local weighted score lowers the same global conditional potential. After all children return, the parent's moments follow by ordinary moment convolution.

For fixed \(r,d\), group size, work per node is \(O(d^h\operatorname{poly}(k))\) arithmetic including each candidate orientation and all sibling updates. Sum over heights via \(\sum_h r^{L-h}d^h\), giving \(O(r^L)\) times polynomial factors when \(r>d\) (an extra \(L\) if tied). For rational seeds use a fixed common denominator for normalized weights. Each \(k\)-th moment monomial contains at most \(k\) root-to-leaf paths, hence \(\le kL\) weights and \(\le kL\) independent orientation probability factors; exterior context coefficients have the same accounting on pieces of those paths, with nonnegative sums over words. This bounds all exact denominator and numerator bit lengths by \(O(kL+L)\) for a fixed seed and group. Exact rational comparisons therefore add only polynomial factors in \(L\). The resulting schedule is deterministic and reusable; this does not assert anything about arithmetic cost of choosing the seed or observed numerical error.

## 4. Replay and prior scope

`f292-replay/check_oriented_moments.py` imports the exact rational **table**, not the source generator, from D791's JSON. Integer-root inequalities certify the \(\alpha\) bracket; an exact Fraction implementation updates sibling contexts, checks that their contribution difference equals the full parent potential difference, and compares final moments with independently expanded word weights. It explicitly covers a finite table with \(Q_{\max}\ge1\), atom endpoint cases, and the actual D791 7-by-4 table.

Weighted-branching/smoothing-transform methods are established (e.g. [Liu, generalized smoothing transformation](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/fixed-points-of-a-generalized-smoothing-transformation-and-applications-to-the-branching-random-walk/738E028383E512A11E529A6C533A400D), [Alsmeyer–Dyszewski, thin tails](https://arxiv.org/abs/1510.06451)); this note does not claim new general probability theory. The application-specific parts are the finite-generation tail and deterministic conditional moment certificate for physical FMM orientations. D792's local macro-block derandomization is a different comparator, not repeated here. No publication.
