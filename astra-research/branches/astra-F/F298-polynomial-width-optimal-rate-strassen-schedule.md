# F298 — Polynomial-width infinite orientation schedules at the exact optimal Strassen rate

**Theorem.** For any fixed orientation table as in D791 with positive mean \(m\) and largest atom \(B<m\), there is **one deterministic infinite orientation schedule** with worst expanded weight \(\le C m^L\) at every depth \(L\), and with only \(O((1+L)^A)\) distinguishable controller states at level \(L\). Here \(C,A\) are seed-dependent constants. For a fixed rational or real algebraic table, a deterministic algorithm constructs a prefix description in \(\operatorname{poly}(L)\) exact bit work. The description includes the transitions and the orientation of every state used at each level, not the exponentially large expanded arithmetic tree. This is separate from cost of performing the underlying \(r^L\) arithmetic products.

For the **true** D791 physical rank-seven Strassen seed (F295), the optimal rate is the same algebraic \(m\approx4.470366719819253\) and one may take width \(O((1+L)^{2\log_2 28})\). F296 shows no constant width can suffice, even when the transitions are time-dependent and separately chosen for each finite depth. Thus this narrows the needed state description from a naively exponential number of tree nodes to a polynomial, without pretending that arbitrary fixed finite width works or the polynomial exponent is optimal. No new rank, stability base, or hardware result is claimed.

## 1. An exactly mean-balanced bank of depth-k macro states

Normalize the table by \(m\), let \(\rho=B/m<1\), let \(d\) be the number of output labels and \(r\) the number of products, and put \(g=|G|\) for the transitive physical orientation group. For macro depth \(k\) use the bank \(G^k\), with \(S=g^k\) start states. Within the block, state \(h=(h_1,\ldots,h_k)\) uses orientation \(h_i\) at **every** descendant arithmetic node at local depth \(i\). For any fixed output prefix \(w=x_1\cdots x_\ell\) of length \(\ell\le k\), a product path \(t_1,\ldots,t_\ell\) has normalized weight
\[
 c_{h,t}(w)=\prod_{i=1}^{\ell}a[h_i^{-1}x_i,t_i].
\]
Under uniform independent \(h_i\), the coordinate \(h_i^{-1}x_i\) is uniform by group transitivity. Therefore the average normalized mass over the whole bank is **exactly one** at every partial macro depth, for every output word:
\[
 \frac1S\sum_{h\in G^k}\sum_{t_1,\ldots,t_\ell} c_{h,t}(w)
   =\left(\sum_t d^{-1}\sum_x a[x,t]\right)^\ell=1 .
\]
This is an exact deterministic identity about a finite bank, not a random test. In particular at the endpoint all \(S r^k\) path weights sum to \(S\) for each full macro word, and individually lie in \([0,\rho^k]\).

## 2. Route all leaves with controlled total incoming mass at every destination

For the next block let its bank have size \(S'=g^{k'}\), where \(k\le k'\le k+D_0\) for some fixed \(D_0\). Assign each current macro leaf \((h,t_1,\ldots,t_k)\) a specific next state. For bookkeeping first consider independent uniform assignments. For given macro output word \(w\) and destination \(s'\), its incoming total across all current starts has mean
\[
 \mu=S/S',\qquad g^{-D_0}\le\mu\le1 .
\]
Its centered fluctuation \(Y\) is the sum of independent centered variables \(c_{h,t}(w)(\mathbf1_{\{\text{assigned }s'\}}-1/S')\), each bounded by \(\rho^k\) in absolute value, with total variance at most \(\mu\rho^k\).

For completeness, a bounded independent centered sum with summand magnitude \(\le b\) and variance sum \(\le V\) satisfies, for fixed positive integer \(\ell\),
\[
 \mathbb E|Y|^{2\ell}\le C_\ell
     \sum_{u=1}^{\ell} V^u b^{2\ell-2u}.
\]
Expand the even power. An index used once vanishes by independence and centering. Each surviving distinct index appears with exponent \(j\ge2\), whence its contribution in absolute value is at most \(b^{j-2}\) times its variance. Group by \(u\) distinct indices and bound each sum of variance products by \(V^u\); all multiplicities are bounded by a constant depending only on \(\ell\). In our case this gives \(\|Y\|_{2\ell}\le C'_\ell(\sqrt{\mu\rho^k}+\rho^k)\le C''_\ell\mu\rho^{k/2}\), since \(\mu\) is bounded away from zero.

Sum these even moments over all \(d^k S'\) pairs. Choose
\[
 \theta=(dg)^{1/(2\ell)}\sqrt\rho<1
\]
by taking a sufficiently large, **fixed** even degree. Then the \(2\ell\)-th root of the total expected potential is \(\le C_1\mu\theta^k\), since \(S'\le g^{D_0}g^k\). Fix the routing of the leaves one by one, each time minimizing the conditional expected sum of even moments over the candidate destinations. The previous conditional score is the mean of the candidate scores, so this is deterministic and does not increase the potential. For the resulting single routing, **all** full-word incoming transfers into **each** destination satisfy
\[
 \sum_h M_w[h,s']\ \le\ \frac{S}{S'}(1+C_1\theta^k).
\]
Here \(M_w[h,s']\) sums the exact normalized path weights from current macro start \(h\) routed to \(s'\) at word \(w\). The bound is on *incoming columns of the transfer*, not on each outgoing row, and it is an inequality, not a claim of exact balancing. The routing depends only on the seed, \(k,k'\), and the arithmetic nodes, never on an output word seen at runtime.

## 3. Invariant across growing macro depths, including every incomplete block

Choose \(k_j=k_0+\lceil A_0\log_2(j+1)\rceil\) for blocks \(j=1,2,\ldots\), with \(k_0\ge1\) and \(A_0\) a fixed positive integer large enough that \(A_0\log_2\theta<-1\). These satisfy bounded increments and
\(\sum_j C_1\theta^{k_j}<\infty\). Use §2 to join each macro bank to the next. At the root choose one state of the first bank. Its unit mass vector is coordinatewise at most \(S_1/S_1\), so the invariant starts with \(C_1'=S_1\). Suppose every output prefix at the start of block \(j\) has state-mass vector bounded coordinatewise by \(C_j'/S_j\). After any full macro word the mass arriving at a next state is bounded by the current cap times the incoming column sum, at most
\[
 \frac{C_j'}{S_j}\frac{S_j}{S_{j+1}}(1+C_1\theta^{k_j})
   =\frac{C_{j+1}'}{S_{j+1}},\qquad C_{j+1}'=C_j'(1+C_1\theta^{k_j}).
\]
The product defining \(C_j'\) converges to a finite constant. For a word ending **within** the block, the exact partial-depth average from §1 shows its total normalized mass is \(\le(C_j'/S_j)S_j=C_j'\). Thus the cap holds at every depth of one infinite schedule. The mean lower \(m^L\) remains compulsory for all trees; no lower game or minimax interchange is used.

The state within macro block \(j\) can be the pair of its start bank label and the product-path prefix in that block. Its width is at most \(g^{k_j}r^{k_j}\le O((1+L)^{A_0\log_2(gr)})\) at actual depth \(L\) since \(j\le L+1\). Transition to the selected next bank state occurs only at the block boundary. This is a depth-wise controller in the exact model ruled nonconstant by F296, not a hidden use of exponential fanout outside the counted states.

## 4. Exact prefix construction

The \(S r^k\) variables, \(S'd^k\) constraint pairs and \(S'\) candidate destinations per leaf are all polynomial in \(j\). To evaluate one conditional score, for each pair sum the moments of its independent remaining or fixed weighted Bernoulli summands by the binomial convolution up to degree \(2\ell\), including signs. This straightforward method, even rebuilding from scratch, uses polynomial work in the counts; no enumeration of all simultaneous routings or full words across multiple macro blocks is required. Each exact scalar operation is over the fixed coefficient field. For degree \(2\ell\) fixed, a monomial contains at most \(2\ell\) depth-\(k\) path weights and at most \(2\ell\) factors of \(1/S'\); numerator/denominator bit sizes in a fixed rational field basis are \(O(k)\) including multinomial multiplicities and sums over constraint pairs. Comparisons in the given real embedding have polynomial bit cost by the nonzero field-norm separation argument of F295. Thus each macro routing is deterministically computable in polynomial bit work in \(j\), and a prefix of total depth \(L\) uses only polynomial work in \(L\). The finite prefix description can be regenerated consistently using a deterministic tie order. The general existence argument for real table entries does not require the table to be computable; the algorithm does.

In exact true D791 Strassen, \(d=g=4,r=7,\rho<453/1000\) by F295. Taking \(2\ell=64\) gives \(\theta^2=16^{1/32}\rho<1/2\), since \((500/453)^{32}>16\). Hence \(A_0=2\) suffices and the displayed width exponent is \(2\log_2 28\). This choice is conservative. Neither the old explicit constant 13 nor the old near-linear-in-expanded-tree runtime is needed here; the prefactor \(C\) is unspecified, and the schedule description now only polynomial in the recursion depth.

## Replay and prior scope

`f298-replay/check_macro_bank.py` verifies exact partial-depth average and a 1-to-2-to-2 variable-size macro bank on the D791 rational dominating table, checks conditional-score differences against the exact quadratic potential, and checks that one nonstationary sequence obeys the incoming-column invariant and prefix propagation by explicit exact transfer. The fixed high moments, summability, and width bounds are analytic above. D792 used macros for a different deterministic prefactor bound; the new mechanism is balanced transfers between banks as their widths grow, and bounding all prefixes by the invariant. The sums-of-independent-moments technique itself is standard (see F292/F293 for related prior). No publication.
