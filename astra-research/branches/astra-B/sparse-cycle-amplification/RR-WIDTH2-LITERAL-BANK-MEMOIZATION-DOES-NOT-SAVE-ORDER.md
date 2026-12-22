# Memoizing first-lane gates does not weaken the literal width-two bank order

**Scoped architecture lower bound, not a rank lower bound for the
masked multiplication tensor.** In exactly the literal bank grammar
of C913 (one first-lane shared gate and one private gate per output,
crossings billed separately by physical pairs, including when those
physical pairs are themselves requested), let \(e\) requested edges be
partitioned into matchings and let the maximum degree on the left be
\(\Delta\). Even with first-lane gate memoization by ordered physical
endpoint sets,
\[
 R-e\ \ge\
 e\frac{2\sqrt{2/\Delta}-2/\Delta}{1+\sqrt{2/\Delta}} .
\]
In particular this is \((2\sqrt2-o(1))e/\sqrt\Delta\) as
\(\Delta\to\infty\), improving the \(e\Delta^{-3/5}\) order recorded
in C913 for its memoized model. For the affine mask this gives
\(Q^3+\Omega(Q^{5/2})\) in the architecture, still far from any
intrinsic claim beyond the basic lower bounds. No four-cycle
hypothesis is needed for this particular improvement.

**Key count.** Call a physical endpoint signature repeated if at
least two different matchings use it. Every requested edge of a
matching in a repeated signature is a *crossing* in any of the
other matchings with the same signature: its endpoints are present
but cannot be matched together again, since requested edges were
partitioned. Thus, if \(e_r\) requested edges are in repeated
signatures, the bank contains at least \(e_r\) distinct physical
crossing pairs. This is true precisely because being a requested
pair in one matching does not remove its (possibly quite different)
crossing corrections in others.

Let \(G\) be the number of unrepeat signatures and \(e_u=e-e_r\)
the number of their edges. Among those unrepeat signatures,
\(\sum_\nu k_\nu^2\ge e_u^2/G\). Each crossing pair occurs in at
most \(\Delta\) instances due to its left endpoint, so the full
bank contains at least
\((e_u^2/G-e_u)/\Delta\) distinct pairs. For each crossing pair,
the C913 two independent error forms remain independent even if
the pair is requested elsewhere: each is a nonzero coefficient in
a different output of the current matching and must be canceled
by a bank entirely on that physical pair. Therefore each distinct
crossing pair still costs at least two ordered products in this
grammar. No first-lane or private product is silently reassigned
as a bank correction.

Writing \(H=R-e\), these counts give \(H\ge 2e_r\) and
\[
  H + 2e_u/\Delta\ \ge\ G+(2/\Delta)e_u^2/G
                 \ \ge\ 2\sqrt{2/\Delta}\,e_u .
\]
If \(G=0\) the bound already follows from \(H\ge2e\).
Otherwise substitute \(e_u\ge e-H/2\) on the far right and
\(e_u\le e\) on the far left to obtain the displayed result.
This allows arbitrary matching sizes, arbitrary exact routing
within a literal crossing pair, and all memoization C913 allowed.

The proof **does not** apply if a correction uses paired factors
mixing multiple physical pairs, if other gates can be repurposed as
crossing corrections, or if systematically different tapes need not
cancel both C913 errors at a crossing. Nothing here rules out a
new architecture approaching the intrinsic first additive term.
