# The sharp quadratic threshold for the Frankl–Wang 3/7 maximum-degree ratio

January 1, 2027 — pure extremal set theory. This is a threshold theorem, not an algorithm, hardware result, or a claim that the original linear-threshold statement was true.

## 1. Statement and comparison

For integers $n\ge k\ge4$, let $M(n,k)=\binom{n-3}{k-3}$. Call an intersecting $k$-uniform family $\mathcal F\subseteq\binom{[n]}k$ bad if
```math
m=|\mathcal F|>M(n,k),\qquad \Delta(\mathcal F)<3m/7,
```
where $\Delta$ is the largest point degree. Let $N_k$ be the least integer $N\ge k$ for which no bad family exists at any $n\ge N$, with $N_k=\infty$ if no such integer exists. This definition does not presume monotonicity in $n$.

**Theorem.** As $k\to\infty$,
```math
N_k=\frac{k^2}{\log(7/6)}+O(k).
```
The leading constant is approximately $6.487159194630882456$.

Moreover, for every fixed $c_0>0$, uniformly for all sufficiently large $k$ and all $n\ge c_0k^2$, each bad family has a seven-point set $V$ and seven triples on $V$ covering every pair exactly once, such that all but at most $C\binom{n-4}{k-4}$ of its members have trace on $V$ equal to one of these triples. Here $C$ is absolute; the required lower bound on $k$ may depend on $c_0$. There is a disjoint partition of the nonexceptional members into the seven triple classes with sizes $w_L$. Writing $E$ for the exceptional count, one has
```math
m/7-4E\le w_L\le m/7+E/2.
```

The original conjecture of Frankl and Wang, *Improved bounds on the maximum diversity*, European Journal of Combinatorics 118 (2024), 103885, Conjecture 6.1 ([publisher](https://www.sciencedirect.com/science/article/pii/S0195669823002032)), proposed the same degree conclusion for $n>100k$. Huang, Liu, Lu and Wu, *Thresholds for the Frankl-Wang 3/7 conjecture on maximum-degree ratios* ([arXiv:2607.02589v1](https://arxiv.org/html/2607.02589v1), July 1, 2026; [v2 withdrawn November 19](https://arxiv.org/abs/2607.02589v2)), Theorem 1, disproved every linear threshold using a truncated Fano family. Their v1 Theorem 3 and Corollary 1 give the historical sufficient threshold $n>(k-3)(7k^4+k)+3$. The withdrawal note states that the results were known or straightforward; it is not an accepted current upper-bound publication. We credit their lower construction and their Lemma 1 on triple-family support below, and give the needed proofs. Our asymptotic upper bound does not require the withdrawn polynomial threshold. The new conclusion is the matching quadratic scale, exact leading coefficient, and additive $O(k)$ control, not the discovery of a linear-threshold counterexample.

There is also important earlier structural precedent: Kupavskii, *Structure and properties of large intersecting families* ([arXiv:1810.00920](https://arxiv.org/abs/1810.00920), [PDF, Theorems 1.11–1.12 and §4.2](https://arxiv.org/pdf/1810.00920)), uses the junta theorem and the weighted intersecting-triple classification of Füredi to identify the Fano-generated extremum at degree-ratio caps above $3/7+\varepsilon$ and below $1/2-\varepsilon$, with $n>Ck/\varepsilon$. That work is credited for the junta/Fano structural method, its weighted rigidity, and the missing-line cross-intersection setup (specifically §4.2, final paragraph); it uses these to increase cardinality under the degree cap above $3/7$. Our question has a strict cap **below** $3/7$, an independent size threshold $M$, and no maximum-cardinality assumption on a bad family. Our additional argument is the strict-endpoint forcing of a missing line, the quantitative balance of the seven actual line classes, and its intersection capacity at the quadratic scale, followed by uniform asymptotics. We prove the required support and weighted rigidity facts in elementary terms so the endpoint proof is self-contained except for the published junta existence theorem.

The literature search through December 2026 and January 1, including current arXiv and GitHub queries for the exact threshold and coefficient, found no equal endpoint asymptotic. The recent Zhang preprint [arXiv:2612.08871v1](https://arxiv.org/abs/2612.08871v1) concerns maximum diversity $m-\Delta$ on a different scale, not this strict degree-ratio threshold. No novelty is claimed for its results or the cited structural ingredients.

## 2. Bounded-center triple reduction

Use the following published existence theorem, without its proof or an algorithm: Dinur and Friedgut, *Intersecting families are essentially contained in juntas*, Combinatorics, Probability and Computing 18 (2009), 107–122, [DOI](https://doi.org/10.1017/S0963548308009309), [author PDF, Theorem 1.5, page 3](https://www.wisdom.weizmann.ac.il/~dinuri/mypapers/intersecting.pdf#page=3). In its original parameterization, for every positive integer $r$ there are constants $j(r),c(r)$ such that, if $1<j(r)<k<n/2$ and an intersecting family has size greater than $c(r)\binom{n-r-1}{k-r-1}$, it is contained, except for at most $c(r)\binom{n-r-1}{k-r-1}$ members, in an intersecting $k$-uniform junta with center size at most $j(r)$. A junta is determined solely by the trace on its center.

Fix $c_0>0$ and consider a bad family at $n\ge c_0k^2$. Put $q=(k-3)/(n-3)$. The ratio
```math
\frac{\binom{n-4}{k-4}}{M}=q=O_{c_0}(1/k)
```
makes the theorem applicable with $r=3$ for all sufficiently large $k$. Let $J$ be the resulting bounded-size center and let $\mathcal B$ consist of all traces of size at most three actually realized by members of both $\mathcal F$ and the intersecting junta. These traces themselves are intersecting: if two were disjoint, extending them to $k$-sets by disjoint points outside $J$ would produce disjoint junta members. There are enough outside points because $n-|J|\ge2k$ eventually. The empty trace is excluded by the same reasoning with two extensions of that trace.

Discard from $\mathcal F$ its members outside the junta and its junta members whose trace is larger than three. The discarded count satisfies
```math
E\le C\binom{n-4}{k-4},\quad C=c(3)+2^{j(3)}.
```
Indeed, each larger trace contains a fixed four-set, and there are at most $2^{j(3)}$ possible traces. Thus $E/m\le Cq=o(1)$, uniformly. The remaining members fall into nonempty groups indexed by the exact traces $B\in\mathcal B$.

If some set of at most two points meets every $B\in\mathcal B$, it meets all $m-E$ retained members. At least one of its points then has degree at least $(m-E)/2>3m/7$ once $E/m<1/7$, a contradiction. So the covering number of $\mathcal B$ is at least three. Every member meets all members; it follows that every trace has exactly three points and the covering number is exactly three.

We give the short support argument from Huang–Liu–Lu–Wu v1, Lemma 1, with its case analysis, so no withdrawn theorem is needed as a black box.

**Support lemma.** An intersecting triple family with covering number three uses at most seven points. Take a three-point cover $T=\{1,2,3\}$. By minimality, for each $i\in T$ there is a triple $\{i\}\cup P_i$ with $P_i$ a two-set outside $T$. The three pairs are pairwise intersecting. Let $S=P_1\cup P_2\cup P_3$. A point $z$ outside $T\cup S$, if used, can occur only in a triple $\{z,i,x\}$ where $i\in T$ and $x$ belongs to both pairs $P_j$ for $j\ne i$: a triple containing two points of $T$ would miss the anchored triple at the third point. Moreover, once $\{z,i,x\}$ occurs, some triple avoids the two points $i,x$, so it must contain $z$ and have the same form with a different first and second coordinate. Thus each additional point has two distinct-coordinate pairs $(i,x)$.

If the $P_i$ form a triangle, $|S|=3$ and the three possible pairs $(i,x)$ have distinct first and second coordinates. There is room for at most one extra point, because any two pairs at the first extra point would both need to meet each pair at the second, forcing equality with both. If the $P_i$ have a common point $a$ and $|S|=4$, every permitted pair has second coordinate $a$, so there are no extra points. If they have a common point and $|S|=3$, write $P_1=P_2=\{a,b\}$ and $P_3=\{a,c\}$. The distinct-coordinate condition at every extra point forces pairs $(3,b)$ and $(i,a)$ for some $i\in\{1,2\}$. Two extra points would produce disjoint triples from those pairs. Finally if all three pairs coincide $\{a,b\}$, each extra point $z$ has pairs $(i_z,a),(j_z,b)$ with $i_z\ne j_z$. Three extra points would force $j_z=i_{z'}=i_{z''}$ by intersecting the two other points' triples, and applying this to two different $z$ gives $i_z=j_z$, impossible. The possible support sizes are therefore at most $3+3+1$, $3+4$, $3+3+1$, and $3+2+2$, respectively. □

Denote the support of $\mathcal B$ by $V$. Each retained member has exactly three points on $V$ since $V\subseteq J$, so
```math
3(m-E)\le \sum_{v\in V}d_{\mathcal F}(v)<|V|\,3m/7.
```
If $|V|\le6$, this contradicts $E/m<1/7$. Consequently $|V|=7$.

## 3. Weighted seven-point rigidity

**Lemma.** Let a nonempty intersecting family of triples on a set of seven points have strictly positive real weights $w_T$. Let $W=\sum_Tw_T$. Suppose every point has weighted degree $D_v=3W/7$. Then there are exactly seven triples, every pair belongs to exactly one triple, and each triple has weight $W/7$.

**Proof.** Suppose two distinct triples share two points, say (abc) and (abd). Write $P=\{a,b\}$, $Q=\{c,d\}$, and let $R$ be the remaining three points. Let $D_{ab}$ denote the sum of weights of triples containing both $a,b$. This is positive. Triples avoiding $P$ must meet both (abc) and (abd), so they are exactly triples of the form $Q\cup\{r\}$ for a subset $S\subseteq R$. Their total weight is $W-D_a-D_b+D_{ab}=W/7+D_{ab}>0$, so $S$ is nonempty.

Since the degree sum on $R$ is $9W/7>W$, some positive triple has at least two points in $R$. Every such triple consists of one point of $P$ and two points of $R$: it must intersect both (abc) and (abd). Its two $R$-points must contain all of $S$ to meet the triples $Q\cup\{r\}$ for $r\in S$. Hence $1\le |S|\le2$.

If $|S|=1$, the two other points of $R$ never occur together and every triple containing either meets $P$. The sum of their degrees $6W/7$ is at most the total weight of triples meeting $P$, namely $6W/7-D_{ab}$. This is impossible.

If $|S|=2$, let $z$ be the remaining $R$-point. A triple through $z$ cannot avoid $P$ and cannot contain any other point of $R$; it must have the form $\{z,p',q'\}$ with $p'\in P,q'\in Q$. A positive triple with two points in $R$ has the form $S\cup\{p\}$ for some $p\in P$. Every triple through $z$ must therefore contain $p$. The equality $D_z=D_p$ forces every positive triple through $p$ to contain $z$, contradicting the positive triple (abc).

Thus distinct triples meet exactly once. Their pair sets are disjoint, so there are at most seven triples. For any positive triple $T$,
```math
9W/7=\sum_{v\in T}D_v=W+2w_T.
```
Each positive weight is consequently $W/7$, which implies exactly seven triples and full coverage of the 21 pairs. □

In such a seven-triple system every point occurs on three lines. It is also maximal as an intersecting triple family. A triple not itself a line has its three pairs on three different lines, contributing two incidences to each of those lines; if it met all seven lines, the total number of incidences would be at least $6+4=10$. But that total is nine. A set of at most two points likewise misses a line.

## 4. Eventual exact triple support and the missing line

For the uniform conclusion, suppose there were bad families along a sequence $k\to\infty,n\ge c_0k^2$ with the actual retained trace family not equal to one of the seven-triple systems of §3. Relabel their seven points by $[7]$, extending the vector of their group sizes by zero for absent triples. Normalize all group sizes by $M$. Each coordinate lies between zero and one, because sets in a group contain its three fixed points. There are 35 coordinates. The sum $W_i=(m_i-E_i)/M_i$ is at least $1-o(1)$, and $E_i/M_i\to0$. Pass to a convergent subsequence of these vectors, with limit sum $W\ge1$. The positive limiting support is intersecting, since two disjoint positive coordinates would have both been present eventually. Each limiting point degree is at most $3W/7$, by the original strict degree inequality and $m_i/M_i-W_i=E_i/M_i\to0$. Their sum is $3W$, so all seven degrees are exactly $3W/7$.

The lemma gives a positive seven-triple system at the limit. All seven traces are then present in each sufficiently late member of the sequence. By maximality no additional triple can occur. This contradicts the sequence assumption. This proves eventual exact support uniformly over $n\ge c_0k^2$, without selecting a bound on $n/k^2$.

For the resulting seven exact trace groups let $w_L$ be their actual (unnormalized) sizes, and put $W=m-E$. Let $D_v$ be the retained point degree. For each line $L$,
```math
W+2w_L=\sum_{v\in L}D_v\le9m/7.
```
Hence $w_L\le m/7+E/2$. Summing the upper bounds for the other six groups yields $w_L\ge W-6(m/7+E/2)=m/7-4E$.

The strict degree cap gives $\sum_{v\in V}d_{\mathcal F}(v)<3m$. Thus some actual member $A\in\mathcal F$ has at most two points in $V$, and misses some line $L$ of the seven. Every member of the line group indexed by $L$ contains $L$ and must intersect $A$. Since $A\cap L=\varnothing$,
```math
w_L\le \binom{n-3}{k-3}-\binom{n-3-k}{k-3}=M p_3(n,k),
\qquad
p_a(n,k)=1-\frac{\binom{n-a-k}{k-3}}{\binom{n-a}{k-3}}.
```
This upper bound counts all sets containing $L$ and intersecting $A$; it does not require (A$ to avoid (V) entirely or impose any additional constraints on the other points. Combining it with the lower line mass and (m>M) gives the necessary bad-family inequality
```math
p_3(n,k)\ge 1/7-4Cq. \tag{1}
```

## 5. Upper threshold

For either $a=3$ or $7$, all sufficiently large $k$, and $n\ge c_0k^2$,
```math
1-p_a=\prod_{j=0}^{k-4}\left(1-\frac{k}{n-a-j}\right).
```
All (x_j=k/(n-a-j)$ lie in ([0,1/2]) and the denominators are at least (n/2). The elementary bound (0\le-\log(1-x)-x\le x^2) on this interval, together with the difference of the reciprocal denominators from (1/n), gives
```math
\left|-\log(1-p_a)-\frac{k^2}{n}\right|
\le \frac{3k}{n}+\frac{2k^2(a+k)}{n^2}+\frac{4k^3}{n^2}
=O_{c_0}(1/k).
```
Indeed the sum of the $x_j$ differs from $(k-3)k/n$ by at most $2k^2(a+k)/n^2$, and the sum of their squares is at most $4k^3/n^2$. Exponentiation on nonnegative arguments is Lipschitz with constant one for $e^{-t}$, giving the uniform expansion
```math
p_a(n,k)=1-e^{-k^2/n}+O_{c_0}(1/k). \tag{2}
```

Take $c_0=1$, and let $f(c)=1-e^{-1/c}$ for $c>0$. Put $c_*=1/\log(7/6)$, so $f(c_*)=1/7$. Equations $1$ and $2$ imply $f(n/k^2)\ge1/7-O(1/k)$ for every bad family with $n\ge k^2$. Since $f$ decreases strictly, for all sufficiently large $k$ this already forces $n/k^2<c_*+1$. On the interval $[c_*,c_*+1]$ the continuous derivative $f'(c)=-e^{-1/c}/c^2$ has magnitude bounded away from zero. The mean-value theorem now gives $n\le c_*k^2+O(k)$. Bad families at $n<k^2$ satisfy this bound automatically. This proves the claimed upper bound for the least universal threshold.

## 6. Matching lower threshold

Use exactly the truncated Fano family of Huang–Liu–Lu–Wu, Theorem 1. On $V=[7]$, the seven lines are
```
123 145 167 246 257 356 347
```
They intersect pairwise, each pair of points is on one line, and each point is on three lines. Take a fixed $k$-set $A$ disjoint from $V$. Form the family consisting of $A$ and, for every line $L$, the sets $L\cup R$ where $R\subseteq[n]\setminus V$, $|R|=k-3$, and $R\cap A\ne\varnothing$. This is intersecting by the line intersections and by its defining condition on $A$. Set
```math
Q=\binom{n-7}{k-3}-\binom{n-7-k}{k-3},
\qquad m=7Q+1.
```
Every core point has degree exactly $3Q$. Every point outside $V$ has degree at most $7\binom{n-8}{k-4}+1$, with equality for points in $A$. For $n/k^2$ in a compact neighborhood of $c_*$, the latter bound is $o(M)$: the binomial coefficient is at most $qM$. Meanwhile
```math
Q/M=p_7(n,k)\frac{\binom{n-7}{k-3}}{\binom{n-3}{k-3}}.
```
The second factor is the product $\prod_{j=0}^3 (n-k-j)/(n-3-j)=1-O(k/n)$, uniformly in that neighborhood. Equation $2$ shows $Q/M=f(n/k^2)+O(1/k)$, which is bounded below by a positive constant there. Hence the maximum degree is exactly $3Q$ for all sufficiently large $k$, and $3Q<3m/7$.

Also $M\to\infty$ in this neighborhood with $1/M=O(1/k)$ (for example it exceeds $n-3$ for sufficiently large $k$ since $1\le k-3\le n-4$). It follows that
```math
m/M=7f(n/k^2)+O(1/k).
```
The constant implicit here is independent of $n$ in that fixed neighborhood. Choose a sufficiently large fixed $B>0$, and set $n=\lfloor c_* k^2-Bk\rfloor$. The derivative bound in a compact neighborhood of $c_*$ implies $f(n/k^2)-1/7\ge bB/k$ for some $b>0$ independent of $B,k$, once $k$ is sufficiently large for this fixed $B$. Choosing $B$ to dominate the uniform error ensures $m>M$. These families are bad and prove $N_k\ge c_*k^2-O(k)$. Together with §5 this completes the theorem. □

## 7. Exact finite evidence and scope

The standard-library Python verifier checks the support-lemma pair configurations and the seven-point incidence cases used in the weighted lemma, all labeled pairwise-single-intersection triple configurations on seven points, all resulting complete systems, a finite family of integer line-mass ledgers, a rational series enclosure of the leading constant, exact binomial product/degree identities, rational exponential enclosures across multiple quadratic scales, and literal small truncated families. It also checks actual strict counterexamples within a fixed linear offset of the predicted threshold at several large values of $k$. Replay with `bash replay.sh` or `python3 -B verify.py | cmp - verified.json`. These are exact checks supporting the elementary finite and quantitative parts, not a substitute for the universal proof or for the cited existence theorems.

The result gives an asymptotic threshold with a linear error band, not an exact formula for every finite $k$. There is no computational transversal construction, sampling or model-training claim.
