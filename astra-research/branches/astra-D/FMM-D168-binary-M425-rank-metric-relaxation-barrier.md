# Exact blind spot of a rank/weight-coding argument for binary MM 4×2×5
A hypothetical rank-r decomposition induces the linear binary code
X ↦ (<W_i,X>)_i, where X is 4×5 and W acts on the output leg.
The weight of this binary word is ≥2 rank(X), since the paired A–B
slice has ordinary matrix rank exactly 2 rank(X).
For an actual minimal rank-r decomposition the AB dyads are independent:
one dependent dyad could be deleted by reassigning its output coefficients.

D162's stronger rigidity observation: any two different binary nonzero
rank-one AB dyads with the same image modulo the output slice subspace
have difference of rank exactly 2. Thus that difference is I₂ tensored
with a rank-one 4×5 outer matrix. Since the dyads sum to that rank-two
matrix, its column/row spaces are exactly the spans of their first and
second factors. Hence the two dyads have the same physical outer
directions and their inner rank-one factors sum to I₂. The partner for
any given dyad, if one exists, is unique: it must use the two specific
outer directions forced by this dyad. There are exactly three unordered
basis/dual-basis decompositions for each of the 15×31 nonzero outer
dyads (GL₂(F₂) has 6 ordered bases). Complete D162 replay checks 260,865
dyads: 258,075 singleton fibres and 1,395 double fibres, no zero.
In particular the associated code has at most floor(r/2) words of
weight 2. On the other two pairings the shared dimensions are 4 and 5,
so every nonzero output slice has ordinary rank ≥4 and the dyad
quotient map is injective.

Neither bound, even with exact nonnegative joint MacWilliams constraints,
can by itself solve the binary rank 32-vs-33 question. Take the linear
systematic code of length 26 consisting of the 20 explicit bits of X,
its four row parity bits, and two extra bits which are the xor of
columns with labels (00,01,10,11,11) across all rows. Every nonzero row
contributes at least two by its parity bit, so the first 24 bits already
give weight ≥2 rank(X). Any word of weight 2 must have exactly one
nonzero row, of Hamming weight 1 or 2; its extra label vanishes only for
the unique zero-labelled single position or the unique duplicated
label pair. Thus exactly 4×2=8 codewords have weight 2, fewer than the
floor(26/2) upper bound. This genuine linear code automatically has
nonnegative joint dual counts. Shortening the unknown bilinear rank is
not implied; this code only disproves sufficiency of the relaxed criteria.
D168 replays all 1,048,576 matrices and the exact joint enumerator.
