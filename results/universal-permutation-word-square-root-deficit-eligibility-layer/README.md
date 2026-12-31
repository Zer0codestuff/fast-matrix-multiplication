# A square-root-deficit lower bound for universal permutation words

## Statement and exact scope

For a finite alphabet of size \(n\), let \(f(n)\) be the minimum length of a finite word over that alphabet that contains **every literal permutation of all \(n\) symbols** as a not necessarily contiguous subsequence. Set \(f(0)=0\).
This note proves, self-containedly,

\[
\boxed{f(n)\ge n^2-10,000 n^{3/2}\quad(n\ge1).}
\]

The constant is deliberately large and explicit; no finite improvement at small \(n\) is claimed. As a minimal consequence, for \(m\ge r\ge1\), every word on \(m\) symbols containing every ordered distinct \(r\)-tuple has length at least \(mr-10,000m\sqrt r\), by restricting to each \(r\)-subset and averaging. The main contribution is the fixed-alphabet square-root-deficit exponent, not this averaging corollary.

The prior asymptotic lower bound is \(n^2-O_\varepsilon(n^{7/4+\varepsilon})\) (Kleitman and Kwiatkowski, 1976). The known upper bound is \(n^2-7n/3+O(1)\). This does **not** close the remaining gap to a linear deficit. The topic is an abstract extremal word problem; no actual compression, sorting, sequence-indexing, data-structure, hardware or implementation performance is asserted.

## 1. Guarded interval deletion

Write \(w=w_1\cdots w_L\) for a universal word and \(F_i\) for its total count of letter \(i\). Take an arbitrary integer interval of positions \(I=[t+1,t+H]\), where \(H\ge1\) and \(0\le t\le L-H\). For each letter \(i\), let \(R_i=R_i(t,H)\) be its count in \(I\).

**Lemma.** Let \(A\) be a proper nonempty set of letters of cardinality \(k\), such that \(R_i<k\) for every \(i\in A\). There is a letter \(j\notin A\) for which deleting the entire interval \(I\) and every occurrence of all letters in \(A\cup\{j\}\) leaves a universal word on the remaining \(n-k-1\) letters. In particular

\[
L-f(n-k-1)\ge H+\sum_{i\in A}F_i-k(k-1). \tag{1}
\]

Here and below the empty alphabet has the empty permutation and minimum length zero.

**Proof.** Among letters outside \(A\), take \(j\) with earliest last occurrence at or before \(t\) (a missing occurrence is assigned position zero). Let \(v\) be the reduced word, and suppose some permutation \(\pi\) of its remaining alphabet is absent. Split \(\pi=\alpha\beta\), with \(\alpha\) the longest prefix greedily embeddable in positions at most \(t\) of \(w\), and let \(p\) be that greedy endpoint (zero for the empty prefix). Necessarily \(\beta\ne\varnothing\), for otherwise \(\pi\) is already present in \(v\). If \(x\) is the first letter of \(\beta\), its last occurrence before or at \(t\) is at most \(p\), by maximality of \(\alpha\). The choice of \(j\) implies the same for \(j\), including the missing-occurrence convention. Thus inserting \(j\) after \(\alpha\) forces the next greedy endpoint strictly beyond \(t\), or makes the attempted embedding fail outright.

Now insert all letters of \(A\), successively choosing the unused letter whose next occurrence after the current greedy endpoint is last among unused letters. A missing next occurrence makes this enlarged permutation absent; in that case append all remaining unused letters in arbitrary order and then \(\beta\). Otherwise the last selected letter of \(A\) must have occurred at least once in each of the \(k\) consecutive disjoint step intervals traversed by these greedy choices: it was still unused at every step, and its next occurrence was at most the selected endpoint. Since these steps began beyond \(t\), they cannot all end within \(I\), as the last selected letter has fewer than \(k\) occurrences there. The endpoint after all of \(A\) is therefore greater than \(t+H\).

The resulting full permutation \(\alpha j A_{\rm ordered}\beta\) cannot be a subsequence of \(w\). Indeed, if its greedy embedding finishes, then its \(\beta\) occurs entirely after \(t+H\), using only remaining letters. Concatenating this embedding with the prefix \(\alpha\) before the interval embeds \(\pi\) in \(v\), a contradiction. Greedy earliest embeddings exist whenever any embedding exists, by direct induction on the letters. Since \(w\) is universal, the reduced word is universal.

The deleted positions include the \(H\) interval positions and all occurrences of letters in \(A\) outside the interval. These are disjoint, and the total number of occurrences of \(A\) within the interval is at most \(k(k-1)\). Ignoring any additional deletions of \(j\) gives (1). \(\square\)

Kleitman–Kwiatkowski's 1976 proof uses a related deletion witness, aligning long gaps of a frequency-bucketed bank of letters and deleting one additional guard. The formulation above is valid for **every** sliding window with small counts, without requiring that words begin the gaps in the window. The crucial new step is to use simultaneously all admissible bank sizes and their integer layers.

## 2. Simultaneous integer eligibility layers

If \(t\) is uniform on \(\{0,\ldots,L-H\}\), then

\[
\mathbb E R_i(t,H)\le \frac{H F_i}{L-H+1}.\tag{2}
\]

Each physical occurrence belongs to at most \(H\) possible windows, even at the boundaries, proving (2) exactly. No cyclic wrapping or probabilistic independence of counts is used.

For arbitrary nonnegative integer cutoffs \(b_i\le K\) indexed by a fixed subset \(J\) of the alphabet, define the integer layer
\[
E_k(t)=\{i\in J:R_i(t,H)<k\le b_i\},\qquad k=1,\ldots,K.
\]
The exact layer identity is
\[
\sum_{k=1}^K|E_k(t)|=\sum_{i\in J}(b_i-R_i(t,H))_+ .\tag{3}
\]
In particular, if every layer has cardinality less than its index, the left side is at most \(K(K-1)/2\). On the other hand, (2) and (3) give the lower estimate of its mean,
\[
\mathbb E\sum_k |E_k(t)|\ge
\sum_{i\in J}\left(b_i-\frac{HF_i}{L-H+1}\right). \tag{4}
\]
These identities will contradict short length. The summation over \(k\) replaces the earlier search for a single densely occupied frequency bucket and avoids the two separate sparsity losses.

## 3. Complete induction with absolute constants

Let \(C=10,000\) and \(B=4096\). A universal word has length at least \(n(n+1)/2\): greedily choose successive unused letters with latest next occurrence. The successive distinct-letter waiting intervals contain at least \(n,n-1,\ldots,1\) positions. Thus the proposed bound holds for every \(n\le4 C^2\), because \(C/\sqrt n\ge1/2\).

For induction, let \(n>4C^2\), assume the theorem below \(n\), and suppose a shortest universal word has
\[
L<n^2-Dn,\qquad D=C\sqrt n,\qquad \delta=D/n<1/2.
\]
Of course \(L\le n^2\) by concatenating \(n\) alphabet permutations. Deleting a most frequent letter leaves a universal word on \(n-1\) letters and deletes at least \(L/n\) positions; by induction
\[
L\ge\frac n{n-1}f(n-1)\ge n^2-n-Cn\sqrt{n-1}\ge n^2-n-Dn.\tag{5}
\]
All arguments now rely only on induction and elementary finite counting.

Set
\[
H=\lceil B n/\delta\rceil,\quad
P=L-H+1,\quad K=\lfloor8H/n\rfloor,quad
J=\{i:F_i\le5n/4\}.
\]
Since \(\sum_iF_i=L\le n^2\), \(|J|\ge n/5\): fewer than \(4n/5\) letters can have frequency greater than \(5n/4\).

Here are the useful constant guards, proved from \(D=C\sqrt n\), \(\delta<1/2\):
\[
\frac{n+H}{Dn}\le \frac{B}{C^2}+\frac{n+1}{Dn}
\le\frac{B+1}{C^2}<\frac3{128},
\qquad H<L,
\qquad K+1<n/16.\tag{6}
\]
For the middle inequality, (5) gives \(L> n^2/2-n\), while \(H\le Bn/\delta+1=(B/C^2)Dn+1< (B/(2C^2))n^2+1\). For the final one, \((K+1)/n\le 8B/(\delta n)+8/n^2+1/n\), and \(\delta n=D>2C^2\), \(n>4C^2\).

For each \(i\in J\) define
\[
d_i=2n-F_i-5D/4,\qquad
b_i=\left\lfloor\frac{H-2n}{d_i}\right\rfloor.
\]
From \(0\le F_i\le5n/4\) and \(D<n/2\),
\[
 n/8 \le d_i\le2n,\qquad 0\le b_i\le K.\tag{7}
\]
Take any window \(t\). Suppose for some \(1\le k\le K\) its layer (3) has at least \(k\) letters. Select a \(k\)-element subset \(A\) of those letters. Each count is less than \(k\), and for all \(i\in A\), \(kd_i\le H-2n\). Therefore
\[
H+\sum_{i\in A}F_i\ge 2n(k+1)-5Dk/4.
\]
By (1),
\[
L-f(n-k-1)\ge2n(k+1)-5Dk/4-k(k-1).\tag{8}
\]
But the supposition on \(L\), combined with induction at \(n-k-1\), gives
\[
L-f(n-k-1)
<2n(k+1)-(k+1)^2-C[n^{3/2}-(n-k-1)^{3/2}].
\]
By (6) and the elementary derivative/integral estimate for \(x^{3/2}\),
\[
C[n^{3/2}-(n-k-1)^{3/2}]\ge(5/4)D(k+1).
\]
Indeed, throughout this integration interval, \((3/2)\sqrt{x}\ge(3/2)\sqrt{15n/16}>(5/4)\sqrt n\). This yields a strict upper bound smaller than (8) because \((k+1)^2-k(k-1)=3k+1\). Contradiction. Consequently every interval obeys \(|E_k(t)|<k\) for all \(1\le k\le K\); by (3),
\[
\sum_k|E_k(t)|\le K(K-1)/2.\tag{9}
\]

We show its mean is far larger. The product controlling (4) satisfies
\[
d_iF_i=(2n-5D/4)F_i-F_i^2\le(n-5D/8)^2.
\]
Applying (5), (6), and \(D^2<Dn/2\),
\[
\begin{aligned}
P-d_iF_i
&\ge (D n)/4-25D^2/64-n-H+1\\
&\ge (7/128)Dn-(n+H)\ge Dn/32.
\end{aligned}
\]
The floor in \(b_i\) loses at most one, so by (7), \(0<P\le n^2\),
\[
\begin{aligned}
 b_i-\frac{H F_i}{P}
 &\ge H\frac{P-d_i F_i}{d_i P}-\frac{2n}{d_i}-1\\
 &\ge \frac{HD}{64 n^2}-17\\
 &\ge B/64-17=47.\tag{10}
\end{aligned}
\]
Thus (4) gives an expected sum at least \(47n/5\). In contrast,
\[
K(K-1)/2\le32(H/n)^2
\le\frac{32(B+1)^2}{\delta^2}
=\frac{32(B+1)^2}{C^2}n
<47n/5
\]
with the stated constants. This contradicts (9). The induction is complete. \(\blacksquare\)

For the stated rectangular-alphabet consequence, restrict a word universal for all ordered distinct \(r\)-tuples to each \(r\)-element subset of its \(m\)-letter alphabet. Every restricted word has length at least \(f(r)\), while the average restricted length is exactly \((r/m)L\) by double counting all occurrences. The bound follows immediately.

## 4. Prior-art gate and limits

- D. J. Kleitman and D. J. Kwiatkowski, “A lower bound on the length of a sequence containing all permutations as subsequences,” *JCTA* 21 (1976), 129–136, [DOI](https://doi.org/10.1016/0097-3165(76)90057-1). Their introduction and Sections II–III give the \(7/4+\varepsilon\) power, employing aligned \((k+1)\)-gaps, frequency buckets and an extra guard. We credit the deletion ancestry explicitly. The simultaneous eligibility-layer average is the new step.
- M. Engen and V. Vatter, “Containing All Permutations,” *American Mathematical Monthly* (2021), §4 and Theorem 8, [DOI](https://doi.org/10.1080/00029890.2021.1835384): describes the exact literal-alphabet model and reports the 1976 asymptotic lower and Radomirović upper \(\lceil n^2-7n/3+19/3\rceil\). Do not confuse this model with unrestricted-alphabet order-isomorphic patterns or contiguous superpermutations.
- J. Davies, “The shortest word containing every permutation of ten symbols as a subsequence,” [Hexagon 2611.00630v1](https://hexagonmath.org/pdf/2611.00630v1) (November 2026), introduction: proves the finite ten-symbol value 83 and still states the Kleitman–Kwiatkowski asymptotic lower exponent. Finite exact values do not settle the claimed power improvement.
- Additional pre/post search through Dec31 2026: literal combinations of universal word, shortest supersequence all permutations, complete word, Kleitman–Kwiatkowski, asymptotic lower bound, 3/2 exponent, arXiv, GitHub, Hexagon. No equal asymptotic result identified. Current work is not represented as a solution of exact \(f(n)\), nor does it imply any computational performance improvement.

## 5. Exact controls

`verify.py` is a deterministic mathematical control fixture (standard Python, no dependencies). It directly checks the guard construction by constructing the missing full permutation whenever a reduced permutation fails, the physical disjoint deletion ledger, actual window-count averages and integer layer identities. Large perfect-square values of \(n\) make all constant arithmetic integral or rational; the fixture checks the frequency product margin and floor drift using exact fractions. These controls illustrate and challenge the proof's ingredients; the general theorem is established above, not inferred from finite experiments.

```sh
sha256sum -c SHA256SUMS
python3 -B verify.py > /tmp/permutation-word-evidence.json
cmp evidence.json /tmp/permutation-word-evidence.json
```

