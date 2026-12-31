# The sharp exponential induced-forest frontier in sparse bipartite graphs

31 December 2026. Pure finite graph extremal theory. The random experiments in
the proof are existence arguments, not an implemented sampling or graph
optimization method. No GPU or LLM measurement is claimed.

## 1. Statement and prior frontier

For a finite simple bipartite graph \(G\), write \(a(G)\) for the largest
number of vertices inducing a forest and \(a_\star(G)\) for the largest
number inducing a disjoint union of stars (including isolated vertices).
For \(d\geq1\), let
\[
  \eta(d)=\inf\{a(G)/|V(G)|-1/2: G\ne\varnothing,\ 
                 G \text{ simple bipartite},\ \bar d(G)\le d\}.
\]
Define \(\eta_\star(d)\) analogously.

**Theorem.** There are absolute constants \(0<c<C\) such that, for all
sufficiently large real \(d\),
\[
 \exp(-Cd)\ \le\ \eta_\star(d)\ \le\ \eta(d)\
          \le\ \exp(-cd).
\]
The lower bound holds for every finite graph (indeed
\(\eta_\star(d)\ge 2^{-\lceil8d\rceil}/8\) for all \(d\ge1\)).
The upper bound is attained in order of magnitude by examples of every
sufficiently large order, with average degree at most \(d\). In particular
this resolves the logarithmic order of the excess, not its sharp leading
constant.

Alon, *Problems and results in extremal combinatorics I*, Discrete Math.
273 (2003), 31–53, Theorems 7.2–7.3 and §7.3
([author manuscript](https://web.math.princeton.edu/~nalon/PDFS/extremal1.pdf),
[DOI](https://doi.org/10.1016/S0012-365X(03)00227-9)),
proved universal excess at least \(\exp(-O(d^2))\), examples with excess
at most \(\exp(-\Omega(\sqrt d))\), and explicitly asked to close the gap.
Conlon, Fox and Sudakov, *Short proofs of some extremal results*,
Combin. Probab. Comput. 23 (2014), 8–28
([arXiv:1212.1300](https://arxiv.org/pdf/1212.1300)), Theorem 2.1,
improved the star-forest lower bound to \(d^{-O(d)}\). The paragraph after
its proof explicitly asks for examples with excess at most
\(\exp(-\Omega(d))\) for the unrestricted forest problem. The theorem here
answers both questions, with matching exponential orders even for the
star-forest lower bound. It does not assert the separate Akiyama–Watanabe
planar \(5/8\) bound, or a regular/max-degree bound.

The 2025 primary article *On maximum induced forests of the balanced
bipartite graphs*, Discrete Applied Mathematics 375, 1–6
([DOI](https://doi.org/10.1016/j.dam.2025.05.029)), still cites Alon's
\(\exp(-\Omega(\sqrt d))\) examples and Conlon–Fox–Sudakov's
\(d^{-O(d)}\) guarantee. The older 2019 Dross–Montassier–Pinlou
paper's description of the latter as \(\exp(-O(d))\) differs from the
actual direct CFS theorem (and in any event does not close the upper
bound). Current targeted arXiv, GitHub, aiXiv/Hexagon and 2025–26 searches
before and after derivation did not locate an equal-scope proof of the
matching exponent or the requested exponential upper examples.

## 2. Lower bound: integrate the collision debit

Write the bipartition as \(A,B\), with \(|A|\ge n/2\), \(n=|V(G)|\),
and \(e(G)\le dn/2\). If \(|B|<n/4\), use \(A\), which already
has size \(>3n/4\). Otherwise, for \(0<p\le1\), take a random
subset \(T\subseteq B\) using independent Bernoulli-\(p\) choices for this
existence argument. Retain every vertex of \(A\) except those with at
least two neighbors in \(T\). The actual induced graph on the retained
set is a star forest: every retained vertex on the \(A\)-side has
degree at most one, and neither side has internal edges.

For an integer \(k\ge0\), put
\[
 f_k(p)=\Pr[\operatorname{Bin}(k,p)\ge2],\qquad
 F(p)=\sum_{v\in A} f_{\deg(v)}(p).
\]
The expected number of retained vertices is exactly
\[
 |A|+p|B|-F(p).
\]
For \(k\ge2\),
\(f_k(p)=1-(1-p)^k-kp(1-p)^{k-1}\), with derivative
\(k(k-1)p(1-p)^{k-2}\). Integration by parts gives
\[
 \int_0^1\frac{f_k(p)}{p^2}\,dp
 =-1+k(k-1)\int_0^1(1-p)^{k-2}\,dp=k-1.
\]
There is no singular boundary contribution at zero because
\(f_k(p)=O(p^2)\); for \(k=0,1\) the integral is zero.
By summing, \(\int_0^1 F(p)/p^2\,dp\le e(G)\).

Let \(J=\lceil8d\rceil\) and \(p_j=2^{-j}\) for \(1\le j\le J\).
Every \(f_k\) is nondecreasing. On \([p_j,2p_j]\),
\[
 \int_{p_j}^{2p_j}\frac{F(p)}{p^2}\,dp
 \ge \frac{F(p_j)}{2p_j}.
\]
These intervals have disjoint interiors, whence
\(\sum_{j=1}^J F(p_j)/p_j\le 2e(G)\le dn\). Some
\(j\) therefore satisfies \(F(p_j)\le p_j n/8\).
As \(|B|\ge n/4\), the displayed expected number of retained
vertices is at least \(n/2+p_jn/8\ge n/2+2^{-J}n/8\).
Some actual choice attains at least this expectation. This proves the
claimed all-\(n\) lower bound, including the unbalanced case above.

## 3. Upper bound: the branch-bank antichain

Fix integers \(L\ge1\), \(N\ge1\) with \(B_0=2^L\) dividing \(N\),
and put \(M=N/B_0\). There are two parts \(X,Y\), each of size \(N\).
Partition \(Y\) into \(M\) blocks of size \(B_0\); think of each block
as the leaves of a complete binary tree of height \(L\).
The \(N-M\) internal tree nodes are distinct abstract objects.

Choose a uniformly random injection of these internal nodes into
\(X\) (uniform over all injections), and for each internal node join
its image to every leaf descending from that node. This is an ordinary
simple bipartite graph with exactly \(LN\) edges: every leaf has
exactly \(L\) distinct strict internal ancestors. No tree edges
between internal nodes are inserted, and the trees are auxiliary
finite combinatorial objects only.

Fix \(T\subseteq Y\), with \(s=|T|\). Call an internal node branching
for \(T\) if **both** its child subtrees contain leaves of \(T\).
In a block with \(k\ge1\) selected leaves there are exactly \(k-1\)
branching nodes: prune away empty subtrees and suppress degree-one
internal nodes, or prove this by induction on the tree height. A
block with zero selected leaves has none. Thus the total branching
bank has size \(b=s-m_T\), where \(m_T\le M\) is the number of
nonempty selected blocks. In particular
\[
 s-M\le b\le s.
\]

For any \(R\subseteq X\), if the induced graph on
\((X\setminus R)\cup T\) is acyclic, the branching nodes whose
images lie outside \(R\) form an antichain under ancestry.
Indeed, two distinct comparable branching nodes have at least
two distinct common selected descendant leaves (take one from
each child of the lower node). Their images are distinct by
injectivity. All four edges of a 4-cycle on these two images and
the two selected leaves are present. This remains a cycle in
every supergraph; no claim about an induced 4-cycle in a graph
with other parts is necessary.

The descendant-leaf sets of pairwise incomparable internal nodes
are disjoint, including across blocks. Each retained branching
node contains at least two selected leaves. Hence at most \(s/2\)
branching nodes can be retained. At least
\[
 b-s/2\ \ge\ s/2-M
\]
of their images must lie in \(R\).

Suppose now \(s\ge4M\) and \(|R|\le s\). Let \(h=\lceil s/4\rceil\).
If this graph has the stated induced forest, at least \(h\) of
the branching images lie in \(R\). Any particular \(h\) distinct
branching nodes have uniformly random distinct images in \(X\).
The probability all lie in \(R\) is zero if \(|R|<h\), and otherwise
is \((|R|)_h/(N)_h\le (|R|/N)^h\le(s/N)^h\), by sequential
counting without replacement. A union bound over the at most
\(\binom b h\le2^s\) possible \(h\)-sets gives
\[
 \Pr[\text{induced forest on }(X\setminus R)\cup T]
 \le 2^s(s/N)^{s/4}. \tag{1}
\]
If \(b<h\), the necessary event is impossible. The bank size does
not depend on the injection. This argument uses actual cycles and
does not merely count a degree or relaxation.

## 4. A constant number of independently relabeled layers

Put \(\gamma=2^{-12}\). Superpose 16 independent copies of the
preceding graph, on the same \(X,Y\) and same fixed leaf blocks,
with independent uniform injections in each layer. Use a further
16 independent copies with roles of \(X,Y\) exchanged (fixed
complete binary trees on blocks of \(X\)). Repeated edges are
identified; this produces a simple graph with at most \(32LN\)
edges. A forest in the union is a forest in every constituent
layer. In a fixed orientation of the construction and fixed
\(T,R\) with \(4M\le s=|T|\le\gamma N\) and \(|R|\le s\),
the 16 bad events in (1) depend on independent injections, so
\[
 \Pr[\text{forest in the union on }(X\setminus R)\cup T]
 \le 2^{16s}(s/N)^{4s}.
\]
Here only one orientation's 16 layers are needed; extra edges
from the opposite orientation cannot remove any cycle.

For \(1\le s\le \gamma N<N/2\), there are \(\binom Ns\) choices
of \(T\) and at most
\((s+1)\binom Ns\) choices of \(R\) of size at most \(s\).
Using \(\binom Ns\le(3N/s)^s\),
the sum of bad probabilities at size \(s\) is at most
\[
 (s+1)\big[9\,2^{16}(s/N)^2\big]^s
 \le (s+1)(1/16)^s,
\]
because \(9\,2^{16}\gamma^2=9/256<1/16\).
Summing over the relevant integer sizes and even extending
the sum to every \(s\ge1\) gives a bound \(31/225\) on the
probability of any such bad pair \(T,R\). If the range is empty,
the bound of course holds as well. A further union bound over
both orientations costs at most \(62/225\).

## 5. Finish the upper bound for large selected sides

Assume \(N\ge D_0=128/\gamma=2^{19}\). Independently add the
ordinary random bipartite graph with the same parts, every
possible edge having probability \(D_0/N\) independently. For
fixed subsets of the two parts with one size at least \(N/2\)
and the other at least \(\gamma N\), the mean number of edges
between them is at least \(64N\). The usual lower-tail
Chernoff inequality \(\Pr[Z\le \mathbb E Z/2]\le
\exp(-\mathbb E Z/8)\) shows that the probability of at most
\(2N\) edges is at most \(\exp(-8N)\). There are at most
\(2\cdot4^N\) such pairs (allowing both choices of the larger
designated side), so the probability of any failure is at most
\(2\cdot 4^N e^{-8N}<1/32\) for \(N\ge1\) (use \(e>2\)).
The expected total edge count in this added graph is \(D_0N\);
by Markov, the probability of more than \(4D_0 N\) edges is
at most \(1/4\). No independence of these last events is needed.

The total possible failure probability is at most
\[
 62/225+1/32+1/4<1.
\]
Consequently there exists a concrete finite simple bipartite
graph \(H_{L,N}\) with at most \((32L+4D_0)N\) edges
having all the good properties above. Its average degree on
\(2N\) vertices is at most \(32L+4D_0\).

If an induced vertex set \(S\) has \(|S|>N+4M\), its larger
part has size at least \(N/2\). Name this part \(X\), using
the appropriate one of the two orientations of the layer
construction. Let \(T=S\cap Y\), \(s=|T|\), and
\(R=X\setminus S\). Then \(s-|R|>4M\), so \(s\ge4M\)
and \(|R|\le s\). If \(s\le\gamma N\), the good
branch-bank property excludes a forest on this set.
If \(s>\gamma N\), the good added-graph property supplies
more than \(2N\) edges inside \(S\); a forest on at most
\(2N\) vertices has at most \(2N-1\) edges. Either
case is impossible. Thus, for every such \(L,N\),
\[
 a(H_{L,N})\le N+4N/2^L.
\]
This handles also sets with both sides large, or one side
almost completely retained, without granting an adversarial
choice of \(T,R\) any independence assumption.

For a real \(d\) large enough, choose
\(L=\lfloor(d-4D_0)/32\rfloor\), a positive integer.
Take any sufficiently large \(N\) divisible by \(2^L\).
This gives average degree at most \(d\), and
\(a(H_{L,N})/(2N)\le 1/2+2/2^L\).
For an arbitrary sufficiently large integer \(n\), choose the
largest such \(N\) with \(2N\le n\) and add \(n-2N<2^{L+1}\)
isolated vertices. The average degree does not increase.
The forest ratio is at most \(1/2+2/2^L+2^L/n\),
at most \(1/2+3/2^L\) once \(n\ge2^{2L}\) and \(N\ge D_0\).
For example, for \(d\ge8D_0+128\) we have \(L\ge d/64\),
and \(3/2^L\le e^{-(\log 2)d/128}\).
Together with §2 this proves the sharp exponential order asserted
in §1.

## 6. Exact reproduction

The companion ordinary Python finite controls check the literal
retained-star construction, exact expectations and dyadic collision
bound, the branch count, physical 4-cycle witnesses and antichain
obstruction, independently enumerated small injections and their
exact hypergeometric probability, superposition across both sides,
and arithmetic constants. These are finite checks of proof
mechanisms, not a substitute for the quantified proofs in §§2–5
or a claim to have generated the asymptotically huge examples.
Run the supplied replay script to reproduce the pinned JSON bytes.
