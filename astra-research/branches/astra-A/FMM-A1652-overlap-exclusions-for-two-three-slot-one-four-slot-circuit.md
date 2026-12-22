# A1652 — Three overlap subfamilies of sizes (3,3,4) also close

Scope: rank-14 completion U of A1463's six-square 21-slot core. Use A1642 (no L-aligned atom or singleton intersection), A1643 (rank-two slices only, identical 3-slot supports impossible), and A1644 (four-slot lifted paired ranks (4,2) or (3,3)). The label rotations here keep the order of the cyclic leading/trailing directions.

Suppose I_A={j,k,a} and I_B={j,k,b} have three slots each, while I_C has four. Their intersection is exactly j,k. For *any* two-slot circuit intersection, its two lifted factors in the third mode are independent: a nonzero combination gives (s_h+δ L_h) from the mixed contraction, so proportionality would put both inner factors on L_h or make them zero. In particular j,k lifted C factors span the trailing C-space of I_A, and thus the entire lifted C-space on (I_A∪I_B) equals the leading C-space on I_B, of dimension three and containing s_C. The inner C-span on that union has dimension at most two.

## No four-slot union

If I_C=I_A∪I_B, its trailing B rank is at least three since I_A alone has leading B rank three. Thus I_C has profile (3,3). On the four-slot union, the lifted A span has dimension three and contains s_A (leading from I_C); lifted B span is exactly that of I_A and contains s_B; lifted C span is the preceding one and contains s_C. Each inner dimension is at most two. This yields a 2×2×2 packet of rank≤3 over the algebraic closure, contradicting minimality of C14.

## Two of the overlap types in a five-slot union

If the union has five slots, denote the I_C slot outside (I_A∪I_B) by p.

- If (I_C={j,k,a,p}), it contains I_A and hence I_C has profile (3,3), with its lifted B span identical to the leading B-space on I_A. The only other slot b can add one dimension, so inner B dimension≤3 over the union. The lifted A space on I_C contains s_A and has dimension three. It contains the trailing A-space on I_B, since the two shared slots j,k span that space by their independent mixed B,C contraction. Thus inner A dimension≤2. Inner C dimension≤3 because p adds only one to the preceding inner C-span of (I_A∪I_B). The packet has format at most 2×3×3, hence rank≤4.
- If (I_C={j,a,b,p}) (or k in place of j), then the two slots j,b span the lifted trailing A-space on I_B, which is therefore contained in the lifted leading A-space on I_C. This leading space contains s_A and has dimension p_A (4 or 3), so inner A dimension≤p_A−1. For B, the shared j,a supply a two-dimensional intersection of I_A's leading B-space (dimension 3 and containing s_B) and I_C's trailing B-space (dimension q_B, either 2 or 3). The whole inner B-span has dimension ≤q_B. Inner C dimension≤3 as before. By A1644 ((p_A,q_B)=(4,2)) or ((3,3)), so again the format is at most 2×3×3 and rank≤4.

The rank bound for 2×3×3 over the algebraic closure is the (n=3) matrix-pencil bound (n+\lfloor n/2\rfloor) (Atkinson–Lloyd, [Bounds on the ranks of some 3-tensors](https://www.cs.otago.ac.nz/staffpriv/mike/Papers/Matrices/BoundsTensorRank.pdf), and the [pencil classification of Ja'Ja'](https://epubs.siam.org/doi/10.1137/0208037)). It includes singular pencils. Thus neither of these five-slot packets can be minimal length five inside C14.

## Remaining scoped cases

For sizes (3,3,4), only (I_C={j,k,b,p}) with five total slots or (I_C={j,k,p,q}) with six total slots survive these particular arguments. In the first the larger circuit contains the *other* size-three circuit; cyclic leading/trailing roles matter so the containment is not equivalent to the excluded first case. Cases with different sizes are open. Further-ray data A1648–A1651: the one native doubly-used ray in each double L quotient is precisely the earlier d direction, lying on the intersection of both A1647 hyperplanes. Pair-event enumeration finds no other native ray realizing two disjoint point-kills or pair-merges. This native census does not classify the full rank-10 locus.
