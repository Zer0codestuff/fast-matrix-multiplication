# Same-operator comparison for the binary S-unit output-linear candidate

Internal prior comparison only. Target: the one-shot affine incidence mask
over \(\mathbb F_{2^m}\), physical endpoints \(N=Q^2\) per side, precisely
\(E=Q^3\) requested entries, inner width \(d=w\) up to \(Q^{10^{-10}}\).
The data ring is arbitrary associative unital and order is A then B.
Both strict \(O(E)\) scalar arithmetic and \(E(1+o(1))\)
paired products are claimed by the candidate, not any bound on square MM.
This checks direct uses of documented prior bounds, not a proof that
no improved adaptation of a prior technique could reach the same result.

* **Alman–Vassilevska Williams** [arXiv:2610.06783v1](https://arxiv.org/html/2610.06783v1),
  Theorem 5, Lemma 11, and the introduction's sharper Corollary 16
  specialization, compute requested entries for arbitrary outer input
  supports. The literal substitution \(N=Q^2,\ |W|=Q^3,\ D=w\)
  satisfies \(|W|\le N^2/\sqrt D\), \(D\le N^{1/18}\)
  at our widths (round to the next power of four if needed).
  Their reported bound \(O(|W|D^{.437}+N^2 D^{-.063})\) becomes
  \(O(Q^3 w^{.437}+Q^4 w^{-.063})\), with a base-term exponent well
  above 3 throughout. Theorem 5 itself likewise has \(N^2\) base area.
  Their leaf estimate's \(M\) counts all output words in a tile; the
  affine incidences do not directly reduce that term. They work with
  bounded integers in a word-RAM formulation, and do not state our
  ordered rank count on every data ring.

* **Karingula–Lovett** [arXiv:2610.15663v1](https://arxiv.org/html/2610.15663v1),
  Theorem 2.1, insert \(n=m=Q^2,\ |W|=Q^3,\ d=w\). For any
  fixed positive exponent \(w=Q^\alpha\) in the claimed range, and
  any valid recursion parameter \(K\ge81\) with \(w^{6K}\le Q^2\),
  \(K\le1/(3\alpha)\) and
  \(K^{\lceil\log_2 w\rceil}<Q\) for large Q
  (since \(\alpha\log_2 K\le(\log_2 K)/(3K)\le0.027\)).
  Therefore every minimum in their recursion sum uses
  \(Q^3\), and the bound's term is
  \(Q^3\,7^{\lceil\log_2 w\rceil}\), not output-linear.
  This calculation rules out the immediate parameter substitution,
  not possible extra affinity-aware pruning of their recursion.
  Bounded-integer bit complexity and exact ring-data circuit
  arithmetic are again separate scopes.

* **Uznański**, [primary thin-work and universal implementation notes](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex),
  is explicitly the fixed-linear subroutine in the candidate.
  Direct application to the complete \(Q^2\times Q^2\) rectangle
  has output area \(Q^4\), not the prescribed affine incidences.
  Likewise dense rectangles contained entirely in the physical
  mask are stars, as two different nonparallel lines have at
  most one common point, and parallel ones none. Merely cropping an
  output of a dense call is not a reduction of its paid area.
  The shared inputs and output work across the **identical sparse
  tiles** are what let this known thin theorem apply locally
  without changing the physical graph or using a smaller field.

* **Existing local matched branches.** The previous all-degree
  asymmetric steering certificate obtains leading paired products
  for a much wider polynomial width but
  \(O(E(\log Q)^2(\log\log Q)^2)\) arithmetic; it explicitly uses
  fixed convolution transforms and does not imply strict \(O(E)\).
  The previous strict \(O(E)\) subfield batched construction works
  at \(m\) divisible by 256 in its given form and also at a larger
  polynomial width. Use that result on its domain: the new result
  trades width constants for **every** large m, including prime
  degrees with no appropriate subfield. Its gains are the common
  small function-space envelopes and their tile-copy reduction, not
  independent rediscovery of the subfield or thin matrix theorem.

* **Primary inputs transferred, not claimed novel.** The
  García–Stichtenoth tower and its degree-b role supply, elementary
  common-divisor-class pigeonhole, Weil bounds, and Sauer–Shelah
  are preceding ingredients. The new connection in the candidate
  uses the many reciprocal functions of the same divisor class to
  meet **simultaneous projected inverse residues** at a positive
  linear number of active roles, while sharing both pole envelopes.
  This permits output-linear batching without the type cost of
  separate exact products or a subfield. It provides no novel
  lower bound on standard dense matrix multiplication or on
  selected-entry algorithms in other models.
