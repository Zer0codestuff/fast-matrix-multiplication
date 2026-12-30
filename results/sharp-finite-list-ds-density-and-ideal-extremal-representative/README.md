# Finite list-DS classes have ideal extremal representatives: exact density with all alphabet, threshold, and dimension parameters

Status: complete standalone proof and exact finite fixtures. This is a finite set-system extremal theorem. It does not claim a new training, prediction, compression, decoding, numerical, or hardware algorithm.

## 1. Statements

Let \(n\ge1\). For each \(i\in[n]\), take an alphabet \([k_i]=\{0,\ldots,k_i-1\}\) and an integer \(1\le\ell_i<k_i\). Split this alphabet into low labels \(0,\ldots,\ell_i-1\) and high labels \(\ell_i,\ldots,k_i-1\). Write \(h(a)=\{i:a_i\ge\ell_i\}\) for the high support of a word. Give each alphabet the two-level partial order in which every low label is below every high label, and distinct labels in the same level are incomparable. The product order compares words coordinatewise.

For a nonempty finite class \(W\) in the product of the alphabets, let \({\cal S}(W)\) be its generalized DS shattering family. A subset \(S\subseteq[n]\) belongs to this family if the projection \(W|_S\) has a nonempty subset \(P\) such that every member has at least \(\ell_i\) distinct neighbors in direction \(i\), within \(P\), for every \(i\in S\). Here two direction-\(i\) neighbors differ only in coordinate \(i\). In particular \(\varnothing\in{\cal S}(W)\). This family is downwards closed: project a witnessing set to a subset of its coordinates, and project the distinct neighbors in any retained direction. For common \(\ell_i=\ell\) its maximum set size is the usual \(\ell\)-DS dimension.

For direction \(i\), partition \(W\) into the nonempty fibers obtained by fixing all coordinates except \(i\). Put
\[
E_i(W)=\sum_{\text{fibers }A\text{ in direction }i}(|A|-\ell_i)_+.
\]
Thus for common \(\ell\), \(\sum_i E_i(W)/|W|\) is the standard \(\ell\)-density in the one-inclusion hypergraph.

**Theorem A (ideal representative).** Every nonempty \(W\) has an order ideal \(B\) in the two-level product order such that
\[
|B|=|W|,\qquad {\cal S}(B)=\{h(b):b\in B\}\subseteq{\cal S}(W),
\qquad E_i(B)\ge E_i(W)\quad(i\in[n]).
\]
Moreover, every DS-shattered set of \(B\) is shattered by an actual Cartesian product of \(\ell_i+1\) labels in each coordinate \(i\) of that set. If all \(\ell_i=1\), then additionally \(|\pi_T(B)|\le|\pi_T(W)|\) for every coordinate subset \(T\), where \(\pi_T\) is the coordinate projection.

Here and below, the order ideal is a new extremal representative, not a local coordinate shift; it need not keep the original elements or all of their shattered sets.

Define the positive mass of a support \(S\) by
\[
M_S=\prod_{i\in S}(k_i-\ell_i)\prod_{i\notin S}\ell_i.
\]
For a nonempty hereditary family \({\cal F}\subseteq2^{[n]}\), let
\(M({\cal F})=\sum_{S\in{\cal F}}M_S\).

**Theorem B (arbitrary hereditary constraints and weighted density).** Fix positive alphabets and thresholds as above, a nonempty hereditary allowed shattering family \({\cal F}\), and nonnegative real weights \(\omega_i\). Among all nonempty \(W\) with \({\cal S}(W)\subseteq{\cal F}\),
\[
\max_W \frac{\sum_i\omega_i E_i(W)}{|W|}
=
\max_{\substack{\varnothing\ne{\cal A}\subseteq{\cal F}\\{\cal A}\text{ hereditary}}}
\frac{\sum_{S\in{\cal A}} M_S\sum_{i\in S}\omega_i}{\sum_{S\in{\cal A}} M_S}. \tag{1}
\]
Every family \({\cal A}\) on the right is realized by the saturated ideal containing exactly the words whose high supports belong to \({\cal A}\). No efficient computation of the maximum over hereditary families is asserted.

Also \(|W|\le M({\cal F})\), with equality attained by that ideal for \({\cal F}\). Every equality class has \({\cal S}(W)={\cal F}\), all its coordinate projections meet the corresponding hereditary cardinality bound, every nonempty direction-\(i\) fiber has at least \(\ell_i\) members, and
\[
E_i(W)=\sum_{\substack{S\in{\cal F}\\i\in S}} M_S .
\tag{2}
\]

**Theorem C (explicit sharp finite dimension-density frontier).** Take common alphabets \(k_i=k\) and common list threshold \(\ell_i=\ell\), with \(1\le\ell<k\), and \(0\le d\le n\). Put
\[
m_t=\binom nt(k-\ell)^t\ell^{n-t},\qquad m_{\le d}=\sum_{t=0}^d m_t.
\]
The following is the exact maximum normalized density among nonempty classes of \(\ell\)-DS dimension at most \(d\):
\[
\boxed{\quad
D^*_{n,k,\ell,d}
=\frac{\sum_{t=0}^d t m_t}{m_{\le d}}
=\frac{n(k-\ell)\sum_{t=0}^{d-1}\binom{n-1}{t}(k-\ell)^t\ell^{n-1-t}}{\sum_{t=0}^d\binom nt(k-\ell)^t\ell^{n-t}} .
\quad} \tag{3}
\]
The numerator is zero when \(d=0\). For \(1\le d\le n\), a class meets (3) **if and only if** its size is \(m_{\le d}\), i.e. it is a maximum \(\ell\)-DS class. At \(d=0\) every admissible nonempty class has zero density, so the equality characterization by size is not valid. These maxima include the maximum over induced subclasses of one-inclusion hypergraphs; taking that maximum cannot increase the sharp universal value (3).

For binary labels and threshold one, (3) is the classical sharp finite one-inclusion density formula. For arbitrary finite alphabets and arbitrary list thresholds it strengthens the dimension-only estimate. Theorems A and B provide the structural replacement behind the formula.

## 2. A small-fiber interpolation fact

We use elementary polynomial evaluations on the indicated finite set of integers over \(\mathbb Q\). This is only an extremal counting argument; there are no field-transfer, tensor, rank-complexity, or implementation claims.

First recall the elimination principle in Hanneke–Meng–Moran–Shaeiri's public proof of their list-DS Sauer inequality. The following localized version also permits different list thresholds. Let \(S\ne\varnothing\), and suppose \(Y\subseteq\prod_{i\in S}[k_i]\) has no nonempty pseudocube in all its coordinates with the specified thresholds. Then every function on \(Y\) is in the span, on evaluation, of monomials \(\prod_{i\in S}x_i^{a_i}\) with \(0\le a_i<k_i\) and at least one coordinate \(i\in S\) having \(a_i<\ell_i\).

Indeed every nonempty subset of \(Y\) must have a word in a direction fiber of size at most \(\ell_i\) for some direction \(i\); otherwise that subset itself is the excluded pseudocube. Choose such a word \(y\) in the current remaining set. Use the full alphabet Lagrange indicator in each coordinate other than \(i\), and the univariate Lagrange indicator of \(y_i\) on the current fiber in coordinate \(i\). Their product is one at \(y\) and zero at all other remaining words, with individual degrees below \(k_j\), and degree at most \(\ell_i-1\) in \(i\). Remove \(y\) and repeat. The resulting polynomials evaluated on the removed words, in removal order, form a triangular array with diagonal entries one. Their evaluation vectors therefore span all functions on \(Y\). Each polynomial is a sum of the claimed monomials. The assertion for empty \(Y\) is vacuous.

This proof is the direct small-fiber elimination and interpolation argument; we state it to make explicit the exact variant used here.

## 3. The direction-preserving ideal representative

For the given \(W\), consider exponent words \(a\in\prod_i[k_i]\) and the monomial evaluations \(v_a=(\prod_i w_i^{a_i})_{w\in W}\), with the usual convention \(x^0=1\), including at zero. Order all exponent words first by increasing \(|h(a)|\), then lexicographically by their integer exponents. Greedily keep an exponent word if its evaluation vector is not in the span of earlier kept evaluations; call the kept collection \(B\). Full alphabet interpolation shows that these evaluations together span all functions on \(W\), so \(|B|=|W|\). Rejected evaluations are combinations of earlier kept evaluations.

**Support property.** If the high support \(S=h(a)\) is not in \({\cal S}(W)\), it is nonempty. Apply Section 2 to the projected class \(W|_S\). The restriction of \(\prod_{i\in S}x_i^{a_i}\) to it can be expressed using monomials with strictly fewer than \(|S|\) high coordinates. Multiply by \(\prod_{i\notin S}x_i^{a_i}\), whose exponents are all low and concern disjoint coordinates. Each resulting monomial thus precedes \(a\) in the primary high-count order. Its evaluation is a linear combination of earlier kept evaluations. Hence \(a\notin B\).

**Order ideal property.** Suppose \(a\) is rejected and \(a_i<\ell_i\). Change only this coordinate to any high value \(b_i\) to get \(b\), and let \(\Delta=b_i-a_i>0\). Multiply an earlier-span relation for \(v_a\) by \(x_i^\Delta\) pointwise. If necessary, reduce powers of \(x_i\) modulo the monic polynomial \(\prod_{j=0}^{k_i-1}(x_i-j)\) so the exponents are below \(k_i\).

Every resulting monomial from an earlier word \(c\) precedes \(b\), as follows. If \(c\) has fewer high coordinates than \(a\), multiplication and reduction can increase its high count by at most one, so it remains at most \(|h(a)|<|h(b)|\). If the two high counts are equal and \(c_i\) is already high, it cannot increase its high count, again strictly below \(b\). In the remaining case \(c_i\) is low and \(c\) is lexicographically earlier than \(a\). Any resulting monomial with a lower high count than \(b\) is already earlier. For one with the same high count, consider the first lexicographic difference between \(c\) and \(a\). If it precedes \(i\), that difference is unaffected even if the power of \(x_i\) overflows and is reduced. If it is \(i\), then \(c_i<a_i\), and \(c_i+\Delta<b_i<k_i\), so no reduction is needed and the difference stays earlier. If the first difference follows \(i\), then \(c_i=a_i\), the changed exponent is exactly \(b_i\), and the later first difference remains earlier. This proves that \(v_b\) also belongs to the span of earlier evaluations and is rejected.

By contraposition \(B\) is closed under changing a high label into any low label at any single coordinate. Iterating such changes proves precisely that \(B\) is an order ideal in the stated two-level product order. The high supports appearing in \(B\) are therefore hereditary, and by the support property belong to \({\cal S}(W)\). Notice that the order was not presumed to be a multiplicative monomial order; the case check above is what proves the requisite closure.

**Shattering family of the ideal.** If a word in an ideal has high support containing \(S\), each of its \(S\)-coordinates can independently be replaced by any low label or kept at that high label. The projection to \(S\) therefore contains a Cartesian product with \(\ell_i+1\) labels in every direction. If a pseudo-cube exists on \(S\), choose a member with the maximum number of high coordinates of \(S\). Were one of its coordinates \(i\) low, its \(\ell_i\) distinct neighbors in that direction, together with the member itself, would need at least one high label since there are only \(\ell_i\) low labels. This would contradict maximality. Thus a witnessing member has every coordinate of \(S\) high and lifts to an ideal word whose support contains \(S\). By lowering the other high coordinates, a word with support exactly \(S\) belongs to the ideal. This proves the claimed exact shattering equality.

**Directional excess.** For direction \(i\), let \(U_i\) consist of the evaluation functions on \(W\) that are univariate polynomials of degree less than \(\ell_i\) along each fiber in direction \(i\). The polynomial is allowed to be different on each fiber. By interpolation on distinct labels, \(\dim U_i=\sum_A\min(\ell_i,|A|)\). This is the direction-space count used in Pabbaraju's public proof of the dimension-only density theorem. Every kept monomial with \(a_i<\ell_i\) lies in \(U_i\), and these evaluations are independent, so
\[
\#\{a\in B:a_i<\ell_i\}\le\sum_A\min(\ell_i,|A|).
\]
Subtract from \(|B|=|W|\); the resulting right hand side is \(E_i(W)\), hence \(\#\{a\in B:a_i\ge\ell_i\}\ge E_i(W)\). In the ideal \(B\), every fiber with any high label contains all \(\ell_i\) low labels (by its closure). Its excess is therefore exactly its number of high labels, whether that number is zero or positive. So this last count is \(E_i(B)\), proving the simultaneous directional inequality.

Finally, if all thresholds equal one, the low label is uniquely zero. Lowering outside a subset \(T\) yields a bijection between projected words in \(B|_T\) and words in \(B\) with zero exponents outside \(T\). The corresponding kept evaluations depend only on \(W|_T\) and are independent. There are at most \(|\pi_T(W)|\) such evaluations. This proves the additional projection property and finishes Theorem A.

## 4. Weighted and hereditary extremal consequences

For the ideal \(B\) of Section 3, let \(a_S\) be the number of its words with high support exactly \(S\). There are \(M_S\) possible words with that support. Set \(p_S=a_S/M_S\in[0,1]\). We have \(p_S=0\) for \(S\notin{\cal F}\).

For \(i\in S\), every kept word of support \(S\) has exactly \(\ell_i\) immediate lower words of support \(S\setminus\{i\}\), all of them kept. Each possible lower word has exactly \(k_i-\ell_i\) potential upper words of support \(S\). Double-counting shows
\[
\ell_i a_S\le(k_i-\ell_i)a_{S\setminus\{i\}},
\quad\text{or equivalently}\quad
p_S\le p_{S\setminus\{i\}} .
\]
Thus \(p_S\) is antitone for inclusion. Its superlevel collections \({\cal A}_u=\{S:p_S\ge u\}\), \(0<u\le1\), are hereditary subsets of \({\cal F}\), possibly empty. We have
\[
|B|=\int_0^1\sum_{S\in{\cal A}_u}M_S\,du,\qquad
\sum_i\omega_i E_i(B)=
\int_0^1\sum_{S\in{\cal A}_u}M_S\sum_{i\in S}\omega_i\,du.
\]
The denominator is positive since \(B\ne\varnothing\). The ratio is a weighted average, with weight \(\sum_{S\in{\cal A}_u}M_S\,du\), of the scores on the right of (1). Empty superlevel collections have zero weight. Theorem A and nonnegativity of the weights give the desired upper bound. For each hereditary nonempty \({\cal A}\), the saturated collection of all words with support in \({\cal A}\) is an ideal whose DS family is exactly \({\cal A}\) by Section 3. Its fiber excess counts high labels, giving equality with its score. This proves (1).

Also, since \(B\) is supported on \({\cal F}\), \(|W|=|B|\le M({\cal F})\); equality means that \(B\) contains every word supported on \({\cal F}\). The support property then implies \({\cal S}(W)={\cal F}\). For a coordinate set \(T\), the retained monomials with exponents zero outside \(T\) have exactly the count
\(\sum_{S\in{\cal F},S\subseteq T}\prod_{i\in S}(k_i-\ell_i)\prod_{i\in T\setminus S}\ell_i\).
They are independent functions of \(W|_T\). The upper bound on this projection, obtained by applying Theorem A on the retained coordinates, is the identical count, because its generalized DS family is contained in \({\cal F}\cap2^T\). The projection is thus maximum.

In particular for \(T=[n]\setminus\{i\}\), the number of retained monomials low at \(i\) is exactly \(\ell_i|\pi_T(W)|\). From Section 3 this is at most \(\sum_A\min(\ell_i,|A|)\), and the latter is at most \(\ell_i|\pi_T(W)|\) because there are \(|\pi_T(W)|\) nonempty fibers. Hence every nonempty fiber has at least \(\ell_i\) members, and all inequalities are equalities. Subtracting from \(|W|\) gives (2). This proves Theorem B including its hereditary equality properties.

## 5. The sharp finite formula and its equality cases

Now suppose the alphabet and threshold are homogeneous and the DS dimension at most \(d\). Put \(a_t=\#\{a\in B:|h(a)|=t\}\), so \(a_t=0\) for \(t>d\). The order ideal property implies
\[
t\ell\,a_t\le (n-t+1)(k-\ell)\,a_{t-1}\qquad(1\le t\le d)
\]
by counting all immediately lower neighbors of rank-\(t\) words. Rank \(t-1\) has the displayed number of potential upper neighbors per word. Since \(m_t/m_{t-1}=(n-t+1)(k-\ell)/(t\ell)\), it follows that \(q_t=a_t/m_t\) is nonincreasing on \(0,\ldots,d\). In particular the density of \(B\), which is \(\sum_t ta_t/\sum_t a_t\), is at most \(\sum_t tm_t/\sum_t m_t\): after multiplication by the two positive denominators, the difference is
\[
\sum_{0\le s<t\le d}(t-s)m_s m_t(q_s-q_t)\ge0 .
\]
The directional excess bound transfers this estimate to \(W\). The second expression in (3) follows by \(t\binom nt=n\binom{n-1}{t-1}\). The saturated support ideal \(|h(a)|\le d\) has dimension \(d\) and attains that density.

Assume \(d\ge1\) and equality holds. Then every \(q_t\) is the same. In particular all rank-0 and rank-1 shadow incidences counted above achieve equality. The bipartite graph connecting all possible rank-0 words to all possible rank-1 words by these order-cover incidences is connected: any two low words can be linked by changes of one low coordinate at a time, with each change going through a common high replacement at that coordinate, and every rank-1 word has low neighbors. Since \(B\) is nonempty it contains a rank-0 word. Closure in the downward direction and equality in the incidence count in the upward direction imply that the retained rank-0 and rank-1 vertices comprise a union of connected components of this graph. Thus they comprise the entire graph, so \(q_0=1\). All \(q_t=1\), therefore \(|W|=|B|=m_{\le d}\).

Conversely a class of that size attains the cardinal bound of Theorem B with \({\cal F}=\{S:|S|\le d\}\). Equation (2) yields exactly (3). When \(d=0\), every one-coordinate projection has at most \(\ell\) labels, hence all fibers have zero excess, so every nonempty admissible class attains zero without necessarily having maximum cardinality. The arguments also cover \(d=n\), where the maximum class is the full product.

## 6. Primary prior art and exact scope

* [Hanneke, Meng, Moran, Shaeiri, An Optimal Sauer Lemma Over k-ary Alphabets, arXiv:2604.12952v1 (April 2026)](https://arxiv.org/html/2604.12952v1), Theorem 2.1 and §2.1, gives the sharp cardinality bound and small-fiber polynomial spanning argument. The authors explicitly raise the structure of DS-maximum classes and the search for more combinatorial proofs in §2.2. We use and credit the elimination argument, not an alleged new proof of their theorem.
* [Pabbaraju, The Optimal Sample Complexity of Multiclass and List Learning, arXiv:2604.24749v5 (November 3, 2026)](https://arxiv.org/html/2604.24749v5), Theorem 1 and §3, proves the dimension-only list density upper bound with sharp asymptotic constant, via the direction-wise subspace count used in Section 3. Remark 2 proves limiting sharpness as \(k/\ell\) grows; it does not determine the exact finite alphabet/length/dimension density or characterize equality at finite parameters. The paper's stronger learning statements are not the subject of these theorems.
* [Rubinstein, Bartlett, Rubinstein, Shifting: one-inclusion mistake bounds and sample compression, JCSS 75 (2009), 37–59](https://doi.org/10.1016/j.jcss.2008.07.005), already gives the sharp binary finite VC density formula. Their binary shifting arguments do not extend directly to DS dimensions in larger alphabets; Pabbaraju's §4 discusses this obstruction. Equation (3) is not new for \(k=2,\ell=1\).
* [Cslib Frontier, ListDSVandermonde/HypergraphExcess](https://www.cslib.io/cslib-frontier/CslibFrontier/MachineLearning/PACLearning/ListDSVandermonde/HypergraphExcess.html), strengthens the dimension-only excess bound to \(d(|W|-1)\). This is consistent with but is not the finite-profile formula or ideal representative here.

A search on December 30, 2026, included these direct primary versions, finite alphabet DS density, extremal/maximum DS classes, shifting and monomial-order approaches, and GitHub. No equal-scope ideal representative or all-parameter finite formula with the stated equality characterization was found. This is a bounded novelty check, not an assertion that all literature has been exhausted. The new step is the active-count-first order and the exact one-coordinate overflow argument, which gives a genuine product ideal despite failure of ordinary multiclass shifting. Theorems A and B then quantify all allowed supports and all directions simultaneously rather than only their summed dimension. The explicit finite density and extremal equivalence in Theorem C follow from this structure. The construction is algebraic; it does not settle the request for a purely combinatorial proof in Hanneke et al. or assert any new learning, efficient representation, or practical performance outcome.

## 7. Exact reproduction

The verifier uses only finite sets, integer polynomial evaluations, and elementary exact integer elimination to check the proof's structural claims on small classes. Run the provided replay shell script. These controls are not a substitute for the universal proof.


The default run checks 657,383 small finite classes / threshold configurations, including 17,663 literal ordered evaluation bases, 92,222 ideal-cover edges, 197,522 nonzero-dimension finite-density equality tests, 25,356 weighted arbitrary-set inequalities, and 53,460 literal weighted hereditary scores. All counts are deterministic; the output records the other checks separately.
