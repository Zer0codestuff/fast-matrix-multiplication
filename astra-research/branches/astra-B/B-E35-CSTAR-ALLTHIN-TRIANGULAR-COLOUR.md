# Three thin masks: triangular colour core for odd E35

For an ordinary directed edge write colours a,b,c,d and
P=a+c, D=a+b, Q=b+d, S=c+d. Assume P+Q=0 in
all three legs, on the same selected directed edges. This is a
strictly thinner condition than P=Q=0 in two legs.

With signs applied by colour row, the 2×2 colour matrix
[[a,b],[-c,-d]] preserves the colour line spanned by
(1,1). Its two diagonal coefficients in the common
triangular basis are D and P (since -Q=P). The
three-distinct-directed-edge sector of the E33 expansion
therefore becomes **two** square matrix traces on the graph;
all off-diagonal colour entries disappear from the trace.

## Six additional products per directed edge

For one fixed repeated phase (X,Y), two pairs of row terms share
P_Y and -P_Y respectively. First combine each pair into one
surviving row product plus an update D_X P_Y into one existing
raw edge receiver (opposite sign for the second physical
receiver). Their outgoing-factor difference is D_Z in the first
block, and S_Z=-D_Z in the second block; the incoming-factor
difference is zero. The surviving row products therefore
coalesce into P_X P_Y · D_Z(out).

The old pair of column terms becomes
D_X D_Y · P_Z(in) because S_X=-D_X and Q_Z=-P_Z.
Each phase costs just two additional products, alongside its two
existing receiver updates. The remaining same-edge auxiliary
3-colour tensor is precisely D_A D_B D_C + P_A P_B P_C; it is
absorbed by changing the output of the extant (A,B) column
product and the (B,C) row product, with multiplicity equal to
the number of allowed third names for the oriented edge.
Every one of its 27 coefficients is replayed over Q by
certify_E35_Cstar_allthin_nonlocal.py. The two-core plus
six-rebate evaluator also matches the original packet on 21
exact random rational arrays at m=3,…,9.

The edge receivers are slots 8 and 0 in A⊗B, slots 7 and 2
in B⊗C, slots 6 and 1 in C⊗A. Exact physical replay has no
overlap between these six tags. If any receiver is already zero
in the projected scheme, its update cannot be charged as free
unless the update also vanishes. The physical replay ledger
checks each receiver and explicitly pays for a missing one.

## Exact physical masks

In each axis pick m native row-sum rays r_i and m paired
column-difference rays alpha_j-beta_j, on m ordinary
labels disjoint from 0 and L. Their cross pairing is identically
zero: the row pairs equally with alpha and beta. An exact common
basis puts the two spaces into disjoint coordinate slots. Each
leg then needs only one m×m literal zero rectangle. On C the
omitted short adapted component cancels in alpha-beta, so
none of the three legs needs an auxiliary logical shift. The
ordinary offsets also cancel already in P+Q.
Replay_E35_Cstar_allthin_physical.py verifies all r_i pairings
and all projected P+Q rows exactly before exporting either
the face-only or the new formula. It runs the identical
common-leg compressor on both.

At d8,m5 the witness tests signs/coupling: elemental core120, 120
new repeated products, 120 updates to existing edge products,
160 old angular products removed. All 21,381,376 exact Brent
coefficients and three blocks pass, and the same compression
produces 2,551 versus 2,451 because the elementary core isn't
fast at this size. No finite-example win is claimed there.

The clique theoretical sector cost is 2 R(M_m)+6m(m-1) before
possible diagonal specialization. The local pure face comparator
uses seven per oriented cycle. All three raw pair ranks for a
single thin face are seven; eliminating one term by the pure
A⊗C relation leaves every pair rank seven. This compares the
literal local solver and does not exclude other local/nonlocal
factorizations or sharper full masked algorithms.
