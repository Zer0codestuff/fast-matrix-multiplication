# The sharp extremal cover cardinality of finite lattices

## Theorem

Write \(e(L)=|\{(x,y):x\prec y\}|\) for the number of ordered covering pairs of a finite nonempty lattice \(L\) on \(n\) elements, where \(x\prec y\) means \(x<y\) and no lattice element lies strictly between them. Then

\[
 \max_{|L|=n}e(L)\sim \frac{n^{3/2}}{2\sqrt{2}}.
\]

In fact, for every such lattice there is a partition of its elements into two classes \(A,B\) such that at most \(5n^{7/5}\) covering pairs fail to have their lower element in \(A\) and upper element in \(B\). The retained covering pairs between the two classes form a simple bipartite graph with no four-cycle, and

\[
 e(L)\le \frac{n^{3/2}}{2\sqrt{2}}+6n^{7/5}.
\]

The limit is exactly equation (2) in S. Hartmann, *On the Number of Covering Pairs in Specified Lattices*, University of Rostock preprint 1995/4, p. 2, attributed there to Bollobás and Rival (1979). The statement is for all finite lattices, not only graded, atomistic, semidistributive, or bounded-width lattices. The exact finite maximum and the optimal error term are not asserted.

This is abstract finite extremal order theory. No lattice representation/recognition, graph-search algorithm, field construction, numerical optimization, or hardware result is asserted.

## 1. Principal-ideal increment budget

For each element \(x\), put \(D(x)=\{z:z\le x\}\) and \(s(x)=|D(x)|\). If \(x\prec y\) and \(x\prec z\) with \(y\ne z\), then \(y,z\) are incomparable and \(y\wedge z=x\). Indeed, their meet lies between \(x\) and \(y\), cannot be \(y\) because \(y\not\le z\), and hence is \(x\). Consequently \(D(y)\cap D(z)=D(x)\).

Thus the sets \(D(y)\setminus D(x)\), over all upper covers \(y\) of \(x\), are pairwise disjoint subsets of \(L\setminus D(x)\). In particular,

\[
 \sum_{y:x\prec y}(s(y)-s(x))\le n-s(x),
 \qquad
 \sum_{x\prec y}(s(y)-s(x))\le n^2. \tag{1}
\]

Fix an integer \(b\ge1\). Retain only the covering pairs of gap \(s(y)-s(x)\le b\). At most \(n^2/b\) pairs were removed, by (1). In the retained directed relation, denote the lower- and upper-cover counts at \(v\) by \(p_v\) and \(q_v\). These are counts of retained pairs of the original lattice, not covering pairs recomputed after any deletion.

## 2. A short-gap two-step bound

For fixed \(c\in L\), consider the finite subset
\[
 R_c=\{a\in D(c):s(c)-s(a)\le 2b\}.
\]
It contains \(c\). Let \(x\in R_c\) have minimum \(s(x)\). If \(a<x\) then \(D(a)\) is a proper subset of \(D(x)\), so \(s(a)<s(x)\). Hence \(D(x)\cap R_c=\{x\}\). Because \(D(x)\subseteq D(c)\),
\[
 |R_c|\le 1+|D(c)\setminus D(x)|=1+s(c)-s(x)\le 2b+1.
\]
There are at most \(2b\) strict lower elements of \(c\) in \(R_c\).

For every pair of endpoints \(a<c\) that has a retained two-step cover chain, let \(\ell_{a,c}\) count the possible middle elements \(v\) with both \(a\prec v\) and \(v\prec c\) retained. Each such pair has \(s(c)-s(a)\le2b\). The number \(M\) of these endpoint pairs is therefore at most \(2nb\).

Any two distinct middle elements \(v,w\) in a single such pair are incomparable and have meet \(a\) and join \(c\). The meet identity follows from their both covering \(a\), exactly as in Section 1. The dual argument gives the join identity, since both are covered by \(c\). An unordered pair of distinct middle elements can therefore occur in at most one endpoint pair. It follows that
\[
 \sum_{a,c}\binom{\ell_{a,c}}2\le\binom n2. \tag{2}
\]
Put \(T=\sum_{a,c}\ell_{a,c}=\sum_v p_v q_v\). If \(M=0\) then \(T=0\); otherwise Cauchy's inequality and (2) give
\[
 T^2\le M\sum_{a,c}\ell_{a,c}^2\le M(T+n(n-1)).
\]
In either case
\[
 T\le M+n\sqrt M\le 2nb+n\sqrt{2nb}. \tag{3}
\]
For the first inequality when \(M>0\), the nonnegative root of the corresponding quadratic is bounded by \(M+n\sqrt M\).

## 3. A one-way bipartite remainder

Assign each element with \(q_v\ge p_v\) to \(A\), and each other element to \(B\). The retained covering pairs that do not go from a lower element of \(A\) to an upper element of \(B\) are counted at least once by
\[
 \sum_{v\in A}p_v+\sum_{v\in B}q_v=\sum_v\min(p_v,q_v).
\]
Using \(\min(p,q)^2\le pq\), Cauchy's inequality and (3), this quantity is at most
\[
 \sqrt{nT}\le \sqrt{2n^2b}+2^{1/4}n^{5/4}b^{1/4}. \tag{4}
\]
Here the last step uses \(\sqrt{u+v}\le\sqrt u+\sqrt v\) for nonnegative reals.

Choose \(b=\lceil n^{3/5}\rceil\), so \(n^{3/5}\le b\le2n^{3/5}\). Adding the removed large-gap pairs in Section 1 to (4), the total number removed is at most
\[
 n^{7/5}+2n^{13/10}+\sqrt 2\,n^{7/5}<5n^{7/5}, \tag{5}
\]
valid for every \(n\ge1\).

The remaining relation is a simple bipartite graph with parts \(A,B\), directed from lower elements in \(A\) to upper elements in \(B\). It has no four-cycle: any two distinct lower elements both covered by some upper element have their join equal to that upper element. They cannot both have two different common upper neighbors. Equivalently the dual assertion holds for distinct upper elements.

Let the unordered shore sizes be \(a\le d\), with \(a+d=n\), and let \(m\) be the remaining number of edges. If a shore is empty then \(m=0\). Otherwise, the sum of the binomial degree counts on the \(d\)-vertex shore is at most \(\binom a2\); Cauchy's inequality gives
\[
 m^2\le d(m+a(a-1)).
\]
Thus \(m\le d+a\sqrt d\). To see this without approximations, the case \(m\le d\) is automatic; otherwise \((m-d)^2\le m^2-dm\le a^2d\). As \(a\le d\), set \(c=d-a\ge0\). The identity
\[
 n^3-8a^2d=4a^2c+6ac^2+c^3\ge0
\]
gives \(a\sqrt d\le n^{3/2}/(2\sqrt2)\). Combining this with (5), and \(d\le n\le n^{7/5}\), proves both asserted bounds.

## 4. Sharpness and near-extremal structure

The old lower construction is the lattice of the points and lines of a projective plane of prime order \(p\), together with bottom and top. Use only its classical cardinalities: \(m_p=p^2+p+1\) points and the same number of lines, each line incident to \(p+1\) points. The resulting lattice has \(n_p=2m_p+2\) elements and \((p+3)m_p\) covering pairs. Their ratio to \(n_p^{3/2}\) tends to \(1/(2\sqrt2)\). This construction and leading constant are classical, not a contribution of this note.

For every sufficiently large integer \(n\), the largest prime \(p\) with \(2(p^2+p+1)+2\le n\) satisfies \(p\sim\sqrt{n/2}\) by the prime number theorem. Adjoining a chain of \(n-n_p\) new elements strictly above the top gives a lattice on exactly \(n\) elements, preserves the old covering pairs, and adds \(n-n_p\) new ones. The upper bound from Section 3 and this lower bound prove the claimed all-\(n\) limit.

There is also a direct stability consequence of the same proof. If \(e(L)=(1/(2\sqrt2)-o(1))n^{3/2}\) along a sequence, its one-way remainder has the same asymptotic size by (5), and both shores have size \(n/2+o(n)\). Indeed, if the smaller shore ratio remains below \(1/2-\epsilon\) on a subsequence, the continuous strictly increasing function \(z\sqrt{1-z}\) on \(0\le z\le1/2\) gives a strict loss in the displayed bound for \(m\).

On either shore of the remainder, write its size as \(d\) and the opposite size as \(a\). Then the degree deviations satisfy
\[
 \sum_{v}(d(v)-m/d)^2
 \le a(a-1)+m-m^2/d=o(n^2).
\]
Both \(a\) and \(d\) are \(n/2+o(n)\), and \(m/d=(1+o(1))\sqrt{n/2}\). In particular, for each fixed \(\epsilon>0\), all but \(o(n)\) elements of either shore have retained degree within \(\epsilon\sqrt{n/2}\) of \(\sqrt{n/2}\). The number of pairs of vertices on either shore having no common opposite neighbor is also \(o(n^2)\), since the degree-pair sum of the opposite shore is bounded above by \(\binom a2\) and below by \((m^2/d-m)/2\), which are both \((1+o(1))n^2/8\). No exact finite classification or lattice isomorphism claim is made.

## 5. Prior-art gate and provenance

- Béla Bollobás and Ivan Rival, *The maximal size of the covering graph of a lattice*, Algebra Universalis 9 (1979), 371–373, DOI [10.1007/BF02488048](https://doi.org/10.1007/BF02488048). The publisher's paper is subscription-access; only the official bibliographic record and the openly hosted secondary primary research paper below were consulted for its statement, not an unauthorized copy.
- Sven Hartmann, *On the Number of Covering Pairs in Specified Lattices*, University of Rostock mathematical preprint 1995/4, June/July 1995. [Official author preprint metadata](https://www.math.uni-rostock.de/math/pub/preprints/preprint/1995/pre95_04.html), [official public 18-page PostScript](https://www.math.uni-rostock.de/math/pub/preprints/preprint/1995/pre95_04.ps). Direct in-memory reading of that public author source (SHA-256 ac69fd3a268aa554d2a38f267fc5f97f138ad81eafdffd7a34ac1d33ffb29d09) verified p. 2 equations (1)–(2): the old lower leading coefficient is \(\sqrt2/4\), and the conjecture is precisely \(\lim_n \operatorname{ex}(\mathcal L;n)n^{-3/2}=\sqrt2/4\) for the class of all lattices. Hartmann's own positive result is for a restricted class with bounded lower/upper cover counts (abstract and p. 11).
- Ralph Freese, [*Algorithms for finite, finitely presented and free lattices*](https://math.hawaii.edu/~ralph/Preprints/algorithms-survey.pdf), §1, Theorem 1 and immediately following text, records the earlier general upper bound \(n^{3/2}\) and the classical projective-plane lattice leading coefficient \(\sqrt2/4\). This note uses only these abstract cardinality comparisons, not its algorithmic material.
- [OEIS A400615](https://oeis.org/A400615), entry created October 1, 2026 and updated October 25, 2026, still references the 1979 bound and reports exact small orders. This is supplemental evidence of current interest, not a primary proof or a priority assertion.

Targeted post-derivation current literature searches on January 1, 2027 for the exact conjecture, the maximum number of lattice covering pairs/Hasse diagram edges, lattice-cover asymptotic constants and the Bollobás–Rival pair of authors (including 2025–2026 arXiv/GitHub and the above primary university sources) found no equal-scope theorem. The new contribution is the all-lattice principal-ideal short-gap inequality combined with the unique meet/join two-step incidence count and quantitative one-way remainder, yielding the conjectured sharp coefficient. No claim is made about undiscoverable or inaccessible same-scope work.

## 6. Reproduction

The standard-library Python fixture is a deterministic check of the displayed finite counting inequalities on explicit elementary lattice orders, including non-graded ordinal concatenations and literal rank-three point/block examples. It does not search for an extremizer or implement a lattice recognition/representation algorithm. The all-lattice theorem is the proof in Sections 1–4, not the finite checks. Run:

    shasum -a 256 -c SHA256SUMS
    bash check.sh

The evidence is exact integer arithmetic, with no numerical tolerance.
