# F109 — a Hamming-distance inequality from minimizing exterior dyads

Fix a binary tensor with n independent native pair directions and target length at most R. Among decompositions with pair quotient dimension at most q choose one with minimum k exterior dyads. Write q' for its actual quota, s for its **total** omitted native pair directions, and K for the true formal quotient kernel (dimension k−q'). Let S send each vector of K to its exact natively expanded correction restricted to those s omitted slots. Then S is injective by F106, and the binary linear [s,k−q'] incidence code S(K) has

`d_min(S(K)) ≥ R−n+s−k+2.`

For v∈K\{0}, choose an exterior coordinate j where v_j=1. Replace the whole linear exterior coefficient assignment T(φ) by T(φ)+T(φ)_j v; this kills exterior j and remains in K. Preserve the decomposition by adjusting the native outputs. Among the s originally omitted native positions only the support of S(v) can become active; already-active positions cost no extra term. Therefore if wt S(v) ≤R−(n−s+k)+1, the new length is at most R with fewer exteriors, contradiction. This argument counts active CP summands and is not a probability bound or approximation. It holds whether or not the exterior output vectors span K, and no new exterior pair is introduced.

## Residual-code consequence

Take n=49,R=48 and let t=s−k≥1. For any actual quota q′, whenever k>2^q′ we must have **t≤3**. Otherwise the code has true minimal distance d₀≥t+1≥5. Puncture at the support of a weight-d₀ word c and divide by the span of c. The kernel of puncturing is exactly the line of c: for any other word x vanishing outside it, one of x,x+c would be nonzero of weight ≤floor(d₀/2)<d₀. For a nonzero quotient word, taking the better of these representatives gives punctured weight ≥ceil(d₀/2)≥3. Therefore we have a code of dimension k−q′−1 and length s−d₀≤k−1, of distance at least three. Padding by zeros to length k−1 leaves its distance and dimension unchanged. Disjoint Hamming balls of radius one imply 2^(k−q′−1)·k≤2^(k−1), hence k≤2^q′, contradicting the hypothesis.

In particular for **q′=3 and any k≥9**, only **s=k+1,k+2,k+3** can occur in an exterior-minimum length≤48 factorization. At k=9, this restricts total native omissions to 10,11,12, not an assumption of exactly ten. For t=2 the parity-check matrix of S(K) has at most 2^(q′+2)−1 distinct nonzero columns, as d₀≥3. For t=3 it has no three distinct columns summing to zero (as d₀≥4); a column set and its translation by any of its columns are disjoint, hence it has size at most 2^(q′+2). Thus, with q′=3, t≥2 implies **k≤29**. At k≥30 an exterior-minimum candidate in quota three could have length 48 but not 47 or less. This is a scope result, not a global binary lower bound.

In the full-coefficient-rank case, the incidence code is the native evaluation code on *all* omitted physical output directions, with the corresponding column uniqueness and geometry additional constraints. The residual argument does not require full coefficient rank.

No conclusion beyond the selected minimum-exterior binary neighborhood and no rank48 integer witness.

The same residual proof shows that for k>2^q′ the incidence code has true minimum distance at most four, not merely t≤3. When t=3 the minimum distance is exactly four: eliminating one exterior using such a word restores at most four old dyads, yielding a binary length≤49 scheme with at least one fewer exterior (not necessarily length≤48).
