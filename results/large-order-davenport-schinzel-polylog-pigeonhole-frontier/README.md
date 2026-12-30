# Pigeonhole-scale Davenport–Schinzel words at polylogarithmic order

30 December 2026. A pure finite-word extremal result, with no text-processing, matrix computation, storage, hardware or empirical performance claim.

Let \(\lambda(s,m)\) be the maximum length of a word on at most \(m\) letters having no adjacent repetitions and no alternating subsequence of length \(s+2\) on two distinct letters. Write \(N_m=\binom m2\), \(L=\lceil\log_2 m\rceil\), and let \(s\ge1,m\ge2\) be integers.

**Theorem A (finite lower and new large-order range).** For \(s\ge 140L^3+1\),

\[
 \lambda(s,m)\ge 1+N_m(s-140L^3).
\]

Consequently \(\lambda(s,m)\sim s\binom m2\) whenever \(m\to\infty\) and \(s/(\log m)^3\to\infty\). This includes **every** fixed positive polynomial order, and subpolynomial orders, unlike the previously verified leading-term result for \(s/\sqrt m\to\infty\). Moreover there are universal \(a,b>0\) such that, for all \(s,m\),

\[
 \lambda(s,m)\ge a m s\min\{m,\,2^{b s^{1/3}}\}.
\]

For example at \(s\asymp\log m\) this gives \(m\exp(\Omega((\log m)^{1/3}))\), a stronger lower growth scale than the earlier quasi-polylogarithmic construction at that order.

**Theorem B (quantitative necessary overhead).** For all \(m\ge16\), \(s\ge1\), with natural logarithm,

\[
 \lambda(s,m)-1\le \frac{sN_m}{1+\log m/(8s)}.
\]

In particular \(s/\log m\to\infty\) is **necessary** for \(\lambda(s,m)/(sN_m)\to1\) as \(m\to\infty\), and \(\lambda(s,m)=o(s m^2)\) for \(s=o(\log m)\). There is still a logarithm-versus-cubic-logarithm gap in the sufficient and necessary leading-term conditions. No matching claim at exactly \(s\asymp\log m\) or all intermediate orders is made.

## 1. Current comparator and definition

For an unordered pair of letters \(\{a,b\}\), project a word onto that pair and contract each run of equal consecutive letters to one. The resulting length is exactly the longest alternating subsequence on this pair. In particular any allowed word has at most \(s\) transitions in this projection, and every adjacent pair of the full word contributes one such transition. The elementary, in fact exact finite pigeonhole bound is therefore \(\lambda(s,m)\le sN_m+1\).

Wellman and Pettie, *Lower Bounds on Davenport-Schinzel Sequences via Rectangular Zarankiewicz Matrices*, Discrete Math. 341 (2018), 1987–1993, directly discuss the intermediate-order regime in §5 and §6. They obtain \(\Theta_s(m^2s)\) in the sense of a constant depending on the fixed positive polynomial-order exponent, more precisely \(\Omega(m^2s/(t-1)!)\) when \(s=\Omega(m^{1/t}(t-1)!)\) for fixed \(t\); their Theorem 5.1 gives a different recursively constructed lower in the subpolynomial regime. Their §6 asks whether quadratic-times-order scale is already attainable at logarithmic order. Fixed-order sharp asymptotics are a separate prior result (Pettie, JACM 2015). Geneson, arXiv:2602.15375v1, Theorem 4, obtains the leading coefficient one relative to \(sN_m\) whenever \(s/\sqrt m\to\infty\), building on Wellman–Pettie and Roselle–Stanton. That theorem includes their previously open diagonal case. The new construction below replaces the polynomial threshold for the actual leading coefficient by a cubic logarithm and gives a new uniform subpolynomial lower; it is not the earlier incidence construction, and does not settle the precise logarithmic order conjecture.

Direct primary checks on 30 December 2026:
- https://arxiv.org/html/2602.15375v1, §§2–5, Theorem 4, actual square-root condition.
- https://arxiv.org/pdf/1610.09774, §§1.2–1.3, 5–6; journal DOI https://doi.org/10.1016/j.disc.2018.03.023.
- https://arxiv.org/abs/1204.1086 fixed-order sharp bounds.
- https://arxiv.org/abs/1810.07175 higher-sparsity variant at order at least alphabet size; not the ordinary 2-sparse leading-term problem.
Targeted current searches by title, order regime and construction found no equal polylogarithmic leading-term theorem. We do not claim a new fixed-order asymptotic.

## 2. A random ordering of all unordered pairs

Pad the alphabet to \(Q=2^L\) letters. We first order its unordered pairs by an abstract rooted partition tree; it is an existence proof, not an actual text or machine computation.

- A node of type \(T(A)\), with \(|A|=2^h\ge2\), partitions \(A\) into equal halves \(A_0,A_1\), using any fixed deterministic partition, and has as children \(T(A_0),T(A_1),R(A_0,A_1)\). A singleton triangle node is empty. The children can be visited in this fixed order.
- A node of type \(R(B,C)\), where \(B,C\) are disjoint equal sets of size \(2^h\), represents unordered pairs with one letter in each set. If \(h=0\) it is a leaf representing its unique pair. Otherwise split **each** set into uniformly random equal halves independently. Visit the four children \(R(B_0,C_0),R(B_0,C_1),R(B_1,C_0),R(B_1,C_1)\) in this order. All equal splits at all different nonleaf \(R\) nodes are fresh independent choices conditional on their sets. In particular the split of the same symbol bank at separate child nodes is *not* shared.

Run the root \(T\) on all \(Q\) letters. Its terminal pair leaves partition the set of unordered pairs exactly: at a triangle node the two internal-pair sets and the cross-pair set are disjoint and exhaustive, and each cross-pair node splits its pair set into four disjoint pieces. Depth-first concatenation gives one order of all \(\binom Q2\) pairs. The sets at a node, referred to as its support, consist of the letters in its leaf pairs, or are empty for a singleton triangle.

Fix two distinct letters \(a,b\). Call a node live for this pair when its support contains both letters. We bound all such nodes simultaneously. The live triangle nodes form a single chain until the two letters separate at a triangle split, of length at most \(L\). At each such triangle, its cross-pair child is live. Before separation they are in the same side of this child; at separation they lie in different sides. There are at most \(L\) roots of the same-side type. If the letters lie in different sides of an \(R\) node they are together in exactly one child until their unique pair leaf; this contributes at most \(L+1\) nodes.

In the same-side case, if that side has \(q\ge2\) letters, the probability of the two remaining in one of the half-sets is

\[
 p_q=\frac{q/2-1}{q-1}\le\frac12.
\]

If they stay together there are exactly two live children, one for each of the other side's halves. If they separate there are none. Conditional on the splits so far, later draws at different child nodes are independent even when their symbol supports overlap. Consequently the number of live nodes below each same-side root is stochastically dominated by the total number of individuals through depth \(L\) of the binary branching process with one initial individual and independently zero or two offspring, each with probability \(1/2\). This domination can be coupled by accepting a two-child outcome with probability \(2p_q\) on a fair two-child branch. The roots are in separate subtrees of deterministic triangle splits, so their dominating variables can be taken independent. This is the reason for requiring independent fresh child splits.

## 3. A simultaneous logarithmic-cubed bound

For the critical binary process let \(X_j\) be total population through depth \(j\), including root at depth zero; set \(\theta=1/(8L^2)\) and \(a_j=\log\mathbb E e^{\theta X_j}\). The exact generating recursion is

\[
 a_0=\theta,\qquad
 a_j=\theta+\log\frac{1+e^{2a_{j-1}}}{2}
     =\theta+a_{j-1}+\log\cosh(a_{j-1}).
\]

Since \(\log\cosh x\le x^2/2\) (integrate \(\tanh x\le x\) for \(x\ge0\)), induction gives \(a_j\le2\theta(j+1)\) for \(0\le j\le L\). Indeed the previous bound is at most \(2\theta j\le2\theta L\), so its square divided by two is at most \(2\theta^2L^2=\theta/4\), and one step consumes at most \(1.25\theta\) beyond it. In particular \(a_L\le 4\theta L=1/(2L)\).

For the sum \(Z\) of the same-side live-node counts of a fixed pair, stochastic domination and the at most \(L\) independent roots yield \(\mathbb E e^{\theta Z}\le e^{1/2}\). Thus

\[
 \mathbb P(Z\ge32L^3)\le \exp(1/2-4L).
\]

There are fewer than \(2^{2L}\) distinct pairs, so a union bound has total failure probability at most \(\exp(1/2-4L+2L\log 2)<1\) for every \(L\ge1\). Fix any successful realization of the finite partition tree. For every unordered pair the number of live internal nodes is at most \(32L^3+L+(L+1)\le35L^3\), including both the same-side trees and the single chain after separation. No assumption of independence across different pairs was made in this union bound.

For the unpadded \(m\)-letter alphabet, drop all pair leaves involving dummy letters from the resulting order. All actual unordered pairs occur exactly once, in the same inherited order. We may analyze projections in the larger tree (deleting leaves cannot increase alternation), and this avoids losing a constant fraction of the sharp leading term from the padding.

## 4. Turn the pair order into one long word

For \(s\ge140L^3+1\), put \(h=s+1-140L^3\ge2\). Replace each pair leaf \(\{x,y\}\) in the full order by an alternating word of length \(h\) on \(x,y\) (choose either first letter, once and for all), then drop all dummy-involving blocks and contract consecutive repetitions in the concatenated word.

Consider the projection onto \(\{a,b\}\). The pair leaf belonging to these two letters contributes a word of length \(h\). Every subtree containing only one of the two letters contributes at most one run after projection and contraction; a subtree containing neither contributes zero. To account for these subtrees, expand only the live internal nodes of the original tree until nonlive subtrees or the unique two-letter leaf are reached. Every live internal node has at most four children, so at most four times the number of live internal nodes of the original tree are nonlive root subtrees in this pruned tree. Projection contraction at concatenation boundaries cannot increase run count. Hence the projected alternating length is at most

\[
 h+4\cdot35L^3=s+1.
\]

Dropping dummy pair blocks and contracting full-word repetitions cannot increase that length. This proves admissibility for every pair, including pairs whose non-leaf appearances were many. No assumption about the ordering of distinct children beyond their contiguous traversal is necessary for this bound.

There are \(N_m\) retained blocks, each of length \(h\). Within a block no consecutive repetitions are present; in the raw concatenation at most one equal adjacency can occur per block boundary, and contraction removes exactly the number of equal adjacencies. The final length is at least \(hN_m-(N_m-1)=1+(s-140L^3)N_m\), proving Theorem A's finite inequality. Together with the pigeonhole upper, this yields the claimed leading term for \(s/L^3\to\infty\).

For the all-orders lower, if \(s\ge280\) set \(j=\min\{\lfloor\log_2 m\rfloor,\lfloor(s/280)^{1/3}\rfloor\}\ge1\) and \(g=2^j\). Use \(\lfloor m/g\rfloor\) disjoint \(g\)-letter alphabets independently. In each, \(140j^3\le s/2\), so the lower above gives at least \((s/2)\binom g2\ge s g^2/8\) letters. Concatenating on disjoint alphabets preserves order \(s\) (a cross-block pair has at most two runs). Since \(\lfloor m/g\rfloor\ge m/(2g)\) and \(g\ge\tfrac12\min\{m,2^{(s/280)^{1/3}}\}\), the stated form holds with absolute constants. For \(s<280\), concatenating alternating words of length \(s+1\) on disjoint pairs, with an extra singleton if desired, gives the same form after a constant adjustment. For \(s=1\) just use distinct letters. This also covers all fixed small alphabets without an asymptotic exception.

## 5. A universal lower bound on unused pair transitions

This argument concerns *every* finite word, not just the preceding construction. It uses only an ordered record of most recent distinct letters, not a storage or algorithmic claim.

Let \(w_1,\ldots,w_\ell\) be a reduced (no immediate repetition) allowed word. Preceding each index, imagine the distinct letters seen so far listed in descending order of last occurrence. Define \(r_i\) as the zero-based position of \(w_i\) on this ordered list, or the length of the list if it has not appeared before. Equivalently \(r_i\) is the number of distinct other letters seen since the previous \(w_i\), or all distinct preceding letters if this is its first occurrence. Thus \(r_1=0\) and \(1\le r_i\le m-1\) for \(i\ge2\).

For every other letter counted by \(r_i\), the projection onto it and \(w_i\) has an actual transition at index \(i\); for any transition at index \(i\) its other letter is counted. (For a first occurrence this uses the fact the other letter already occurred.) If \(t_{ab}\) is the number of transitions in the projected reduced word of that pair, then exactly

\[
 \sum_i r_i=\sum_{a<b}t_{ab}\le s N_m,\qquad
 D:=\sum_{i=2}^{\ell}(r_i-1)=\sum_{k=2}^{m-1}A_k,\qquad
 A_k=|\{i:r_i\ge k\}|.
\]

In particular \(\ell-1+D\le sN_m\).

Let \(M\) be the number of distinct unordered pairs occurring as adjacent letters anywhere in the full word. Every occurrence is an actual transition in the corresponding projection; hence \(\ell-1\le sM\). Also, for each \(2\le k\le m-1\),

\[
 M\le\binom k2+(k-1)A_k.\tag{*}
\]

To see this, track the set of the \(k\) most recently seen distinct letters (or all seen so far if fewer than \(k\)). Each actual adjacent pair shares this set just after its second letter is read. The initial formation of the set, until it first contains \(k\) letters, introduces at most \(\binom k2\) co-present unordered pairs in total. Afterwards an occurrence with rank less than \(k\) does not change set membership; rank at least \(k\) makes one letter enter and at most one leave, creating at most \(k-1\) previously unrecorded co-presences. This proves (*) even for letters that have never occurred before, and even when the initial set never fills.

If \(M\ge16\), for \(2\le k\le\lfloor\sqrt M\rfloor\) we have \(\binom k2\le M/2\), so \(A_k\ge M/(2(k-1))\). The upper endpoint is at most \(m-1\) because \(M\le N_m\). Summing and using the harmonic bound gives

\[
 D\ge \frac M2 H_{\lfloor\sqrt M\rfloor-1}
 \ge\frac M2\log(\lfloor\sqrt M\rfloor)
 \ge\frac M8\log M.\tag{**}
\]

For the last inequality, \(\lfloor\sqrt M\rfloor\ge\sqrt M/2\), and when \(M\ge16\), \(\tfrac12\log M-\log2\ge\tfrac14\log M\). If \(m\ge16\) and \(M\ge m\), (**), \(\ell-1\le sM\) and the upper bound on \(\ell-1+D\) show

\[
 (\ell-1)\left(1+\frac{\log m}{8s}\right)\le sN_m.
\]

If \(M<m\), the bound \(\ell-1\le sm\) suffices for exactly the same conclusion, since \(m(1+\log m/(8s))\le N_m\) for \(s\ge1,m\ge16\) (use \(\log m\le m\)). This proves Theorem B. In particular when \(s/\log m\) is bounded along an unbounded subsequence, the right side is a bounded factor strictly below \(sN_m\) along that subsequence. If \(s=o(\log m)\), the factor tends to zero. At fixed small order stronger classical bounds are of course known.

The overhead proof and the fresh independent splitting argument are separate. The former does not prove that the cubic-log lower range is sharp. The latter does not require the overhead bound, and is not obtained by combining the older large-order sequences.

## 6. Reproducibility and attribution

The exact companion enumerates actual finite abstract forbidden words and their pair projections and most-recent-letter rank counts, verifies the inequality (*) through physical set changes, computes exact balanced split probabilities, and verifies the tree proof by actual pair-leaf orders, pruned supports and constructed alternating blocks, including non-power-of-two alphabet padding and independent splits at repeated supports. It also checks the finite branching distribution and rational moment recurrence as finite controls. Probability and asymptotic proofs above are analytic; the finite checks do not replace them. The particular choice of the constant 140 is only a universal convenient bound.
