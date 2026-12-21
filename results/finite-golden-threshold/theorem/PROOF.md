# The true finite golden threshold at all sufficiently large square sizes

Consider ordinary N-square matrix multiplication restricted to
three arbitrary equal k-dimensional linear subspaces, over any
fixed field. Let R_N(k) be the minimum exact rank and Z_N its
largest zero dimension. Write τ=(√5−1)/2, w=√5,
q=floor(τN), r=τN−q, and

    B=(N−1)(q+1),    D=(N−1)²−(N−1)q−q².

There is a **constant-size exact integer formula for Z_N valid
for every sufficiently large N**, with no excluded near-cutpoint
sizes. It is independent of the field:

1. For each u,v≥0 with u+v=m≤4, and i,j in {-1,0,1,2,3}, put
   y=q+i,z=q+j (skip invalid sizes). Take the minimum of

       (N−m)y+Nu,    (N−m)z+Nv,    N²−yz.

2. Include the additional candidate min(B+1,B+D).
3. Take the maximum of these finitely many integer candidates.

The collapse to a constant-size menu is the point: a word DP
already decides each finite zero instance, but does not provide
this explicit eventual threshold. The formula gives exact Z_N
even on arbitrarily narrow arithmetic approaches to phase
junctions. Values for a sufficiently large N require at most
376 candidate tests (375 ordinary candidates and one altered
candidate). No effective cutoff N₀ is claimed.

**True-threshold rank transition.** For integer 2≤δ=O(N),

    log_N R_N(Z_N+δ) = (1 + (log_N δ)/4)² + o(1)

uniformly over square sizes, including at every phase junction.
For the exact first positive step one instead has the uniform law

    R_N(Z_N+1) = Θ(N)                          if D≥1,
    R_N(Z_N+1) = Θ(min(N,1−D))                 if D≤0.

Along r→τ with D≤0 this is the exact integer 1−D, not just
a Θ claim. In particular true first-positive ranks range from
the exact value 2 on infinitely many square sizes through
every asymptotic exponent in [0,1]. These are retained-subspace
results; none asserts a new record for unrestricted multiplication.

## 1. Witnesses and structural input

The ordinary candidate has u Y-only and v Z-only X exceptions.
Normal X vertices meet Y1,Z1 of sizes y,z. YZ contains every
edge except Y1×Z1. This graph is triangle-free and has the three
displayed capacities. The altered candidate uses m=1,u=1,
y=q,z=q+1, adds one x*–Z1 edge from the Y-only exception and
deletes all Y0 neighbors of its endpoint. This is again
triangle-free and its three capacities are B+1,B+1,B+D.
All candidates are attainable by trimming to their minimum,
over every field and even with literal coordinate maps.

The structural statements previously proved and used here are:
- [True golden first-order completion](../structure/PROOF.md):
  Z_N=τN²+NF(r)+o(N). Every graph whose three counts are at
  least τN²−O(N) and max book o(N) has only o(N) forbidden
  incidences relative to some generalized C5 template, with
  bounded m,i,j. A book is the set of triangles on one edge.
- [Eight open phases](../phases/PROOF.md):
  Exact formulas and matching ranks on compact subintervals
  of the eight open ranges. The exact candidate above attains
  each stated threshold there.
- [Microphase](../micro/PROOF.md):
  On every sequence r→τ, rank at B+1 equals max(0,1−D);
  rank at B+2 is Θ(N). In that proof take the **complete**
  template for the upper at B+2: keep XY=B+1 and YZ=C,
  add one XY and two XZ edges, then trim YZ to B+2.
  We will also use its stronger combinatorial observation:
  any graph with max book o(N) and all counts at least
  B+2+o(1) cannot occur on r→τ, because the forced template
  has XY capacity B+1 and forbids all extra XY edges. Here
  B+2+o(1) on integer counts means eventually at least B+2.

The new work is closing every remaining rotation junction.
For a contradiction sequence where min pair count exceeds the
candidate, the candidate's leading value is already τN²+NF(r):
bounded m=0/1 templates attain that leading function, as in
the first-order proof. Completion gives, on a limit subsequence,
fixed integers m,i,j with l=i+j and a=i+u,b=j+v satisfying

    a+b=l+m,      a,b ≥ A_m := F(r)+r+τm,
    τ(2r−l) ≥ F(r).

In these inequalities r denotes the limiting phase value.
For a finite direct check of the integer solution lists, put
p=floor((l+m)/2) and take the best possible l=2p−m.
Even for real p the envelope is at most
−τ(2τ−1)m/w, whereas F(r)≥−2τ/w. Thus m≤8.
Also F(r)≥−r and F(r)≥2τ(r−1) give 0≤l≤2 from
the incident sum and opposite capacity. Both a,b are
nonnegative, so the displayed integer lists admit the
bounded exact arithmetic check in the replay.
For actual graphs, allowed missing counts are at most the
leading capacity surplus times N plus o(N). This follows
exactly by taking template capacity minus actual pair count
plus the o(N) forbidden incidence count. The estimates below
concern the actual graph; a forbidden edge giving a book of
linear size contradicts the hypothesis max book o(N).

## 2. The seven junctions and the cyclic wrap

Write the phase cutpoints, in increasing order, as

    a₀=τ/w, d₀=(2−2τ)/w, b₀=1/w, τ,
    c₀=(1+τ)/w, e₀=(3−2τ)/w, g₀=2/w.

**Regular junctions d₀,b₀,e₀,g₀ and the limits 0 and 1.**
The integer inequalities yield the following complete lists
of (l,m,a=b) and limiting bounds h on each individual
incident miss count divided by N:

| limiting r | (l,m,a=b) possibilities | h in that order |
|---|---|---|
| 0 | (0,0,0) | 0 |
| d₀ | (1,1,1), (1,3,2) | 2τ−1, 0 |
| b₀ | (1,1,1) | 0 |
| e₀ | (2,0,1), (2,2,2), (2,4,3) | 4τ−2, 2τ−1, 0 |
| g₀ | (2,0,1), (2,2,2) | 2τ−1, 0 |
| 1 | (2,0,1) | 0 |

The YZ capacity slack is zero at every listed limit, so
allowed YZ misses are o(N). For d₀,e₀,g₀, use l fixed to 1
or 2 as in the open YZ-limited region, taking the closed
ceil inequality a_m≤(l+m)/2. At b₀ the meeting m=1 tent is
its unique winner (strictly better than m=0 or m≥2); the
l=1 choice is forced and its incident and YZ bounds tie.
At 0 and 1 the only m with leading surplus zero is m=0,
then the winning q or q+1 determines l. These facts also
follow directly from the three displayed inequalities.

No ordinary forbidden incident edge survives: it would
see ≥(τ−h−o(1))N common neighbors in the macroscopic
chosen group. No forbidden Y1–Z1 edge survives: it would see
≥(1−2h−o(1))N normal X neighbors. Here h<τ and 2h<1
even at h=4τ−2. If m>0, h≤2τ−1<τ²; any wrong-side
exception edge then sees at least (τ²−h−o(1))N common
neighbors, since its allowed side was full and the YZ
misses total o(N). Thus the actual graph is a subgraph of
its complete template. The indicated m values are at most
4 and i=a−u,j=b−v lie in the finite permitted range.
One pair is consequently capped at the candidate maximum,
as desired.

**Junction a₀.** The closed integer solutions are
(l,m,a,b)=(0,0,0,0); (1,0,0,1) and its swap;
(1,1,1,1); and (1,3,2,2). For l=1 with m=1 or 3 the
combined incident missing budget is at most 2(1−τ)N+o(N)<N,
so a forbidden Y1–Z1 edge has a linear book. Actual YZ is
then capped by N²−q(q+1)+2, attained with the m=3 extreme,
since its incident slack tends to 2−3τ>0.

For l=0,m=0 both incident capacities equal Nq and their
actual allowed misses are o(N). To exceed Nq in both pairs
requires a forbidden X–Y0 and a forbidden X–Z0 edge. The
former requires (τ−o(1))N YZ holes in its Y0 row against
Z1, and the latter as many in its Z0 column against Y1.
These lie in disjoint blocks, whereas the total allowed YZ
miss budget is (τ+o(1))N. Contradiction.

For the unbalanced l=1,m=0 option, assume y=q,z=q+1, as the
other option swaps Y,Z. To exceed Nq requires a forbidden
edge x–Y0. Here the YZ capacity is tight to order N, so its
allowed misses total o(N). Therefore x can have only o(N)
actual Z-neighbors in Z1 (otherwise that edge would have
a linear book), and only o(N) outside Z1 by the previous
completion. Retype this x as a Y-only exception. This
enlarges its allowed Y-neighborhood to all Y and discards
from allowed labels just its o(N) actual Z-neighbors.
The new completed template still has only o(N) forbidden
incidences, and its parameters are l=1,m=1,a=b=1.
Apply its YZ cap as in the first paragraph. Thus one pair
is always bounded by max(Nq,N²−q(q+1)+2), and both terms
are attained by menu witnesses near the cut.

**Junction c₀.** The closed solutions are (l,m,a,b)=(1,1,1,1);
(2,0,1,1), (2,2,2,2), (2,4,3,3); and the additional two
unbalanced (2,1,1,2),(2,1,2,1). For l=2 with even m the
earlier YZ bottleneck argument works also at this limit:
m>0 has combined incident misses <N by a fixed margin;
m=0 can have at most one forbidden YZ edge and therefore
cannot beat m=4. The upper N²−q(q+2)+3 is attained at m=4,
whose incident slack tends to 2−3τ>0.

For l=1 there is one Y-only exception x*. The incident
allowed misses are o(N) and the total YZ budget is
(τ+o(1))N; no forbidden Y1–Z1 or x*–Z0 can survive.
If there is an ordinary forbidden X–Y0, it costs
(τ−o(1))N holes in its Y0 row against Z1. This forbids
an ordinary X–Z0 (disjoint block), and forbids an exceptional
x*–Z1: the latter needs (τ²−o(1))N holes in its Y0 column,
with intersection at most one edge with the first row.
Thus the XZ count is at most B. If instead there is an
ordinary forbidden X–Z0, the first case is impossible, so
XY has no forbidden incidences and its count is at most B+1.
If neither occurs, at most one exceptional x*–Z1 survives
because 2τ²>τ; again XZ is at most B+1. The altered
candidate attains B+1 near c₀, since its limiting YZ
headroom τ exceeds τ².

Finally consider l=2,m=1 and orient the exception as Y-only.
Here YZ misses total o(N) since its capacity is tight to
order N. If a=1,b=2 then y=q,z=q+2 and XY capacity is B+1.
Exceeding B+1 requires a forbidden ordinary x–Y0, because
x* already has all Y allowed. As above x has only o(N)
Z-neighbors and is retyped as a Y-only exception, yielding
l=2,m=2,a=b=2 with o(N) forbidden incidences. If a=2,b=1
then y=z=q+1 and XZ capacity is B. Any **ordinary** forbidden
x–Z0 requires x to have only o(N) Y-neighbors; retype it
as Z-only, again obtaining l=2,m=2,a=b=2. If there is no such
ordinary forbidden edge, exceeding B requires x* to have
a Z-neighbor. Since YZ holes are o(N), this means x* has
at most (τ+o(1))N Y-neighbors (if the neighbor is Z0 it has
only o(N); if Z1 it has only o(N) neighbors in Y0).
The normal X vertices have XY capacity B, and the count
is at least B+O(1), so their XY allowed misses total at
most (τ+o(1))N: ordinary forbidden XY is impossible here,
because XZ is the tight incident bank with o(N) missing
allowed edges overall and YZ also has o(N) misses.
The normal XZ misses are o(N) by that same tight capacity.
Any forbidden Y1–Z1 now has (1−τ−o(1))N common normal X
neighbors, impossible. The YZ count is then at most
N²−(q+1)², which is below the m=4 attained capacity.
In all cases some pair is bounded by
max(B+1,N²−q(q+2)+3), closing this junction.

**Junction τ.** The microphase gives the exact zero
threshold B or B+1 according as D≤0 or D≥1. These
values are attained by the two menu candidates
just described. Thus even along this junction every
zero is bounded by the menu.

Every r sequence has a convergent subsequence in [0,1].
The established open-phase results, exact junction
analysis, and attainable menu therefore prove the formula
for all sufficiently large N, by contradiction. The
limiting proof does **not** say that an extremizer is
necessarily isomorphic to a menu graph; it proves that
its equal cardinalities are attained by one.

## 3. Uniform rank conclusions

For 2≤δ=o(N), suppose on a countersequence that removing all
H=o(δ) books of size at least N/log N leaves only smaller
books. This cleaned graph has min counts exceeding Z_N
and the same leading profile as the threshold.
Away from r→τ, the open-phase and junction arguments just
proved bound at least one count at the exact menu maximum
for such a low-book graph. Near r→τ, the cleaned integer
counts are at least B+2, since Z_N≥B and δ−H≥2 eventually
(when δ is bounded, H=0 eventually). The microphase cap
of the XY count below B+2 then applies. Contradiction.
For δ=O(N) bounded below by a fixed multiple of N along
a subsequence, generalized completion and the first-order
function F alone already contradict a cleaned count
Z_N+δ−o(N). Therefore Ω(δ) marks exist in all cases.
The previously proved book shape transfer now gives the
lower exponent. Exact crop telescoping from a maximizing
menu graph supplies the upper; the group sizes are
macroscopic and the altered candidate changes only one
exceptional row/column, so the three missing rectangles
can take the required balanced crops.

For δ=1 with r bounded away from τ, no rank-o(N) sequence
could yield a pivot graph of max book o(N): any such graph
contradicts the exact template cap above Z_N. Since a book
is a matching matrix slice, its size bounds border rank,
hence the original exact rank. Adding at most three edges
to a trimmed zero witness gives rank O(N).
For r→τ and D≥1, use the microphase rank at B+2; for
D≤0 use its exact 1−D at B+1. Finally, on any subsequence
where r stays away from τ and D≤0, the identity
D=(wr−1−τ²)N+O(1) gives min(N,1−D)=Θ(N).
Taking subsequences proves the stated uniform Θ formula.
The exact Fibonacci subfamily from the microphase gives
all the first-positive logarithmic limits in [0,1].

## Sources and replay

This is built on the weighted triangle criterion of
[Bondy et al.](https://perso.ens-lyon.fr/stephan.thomasse/liste/triangle.pdf),
[triangle removal](https://arxiv.org/abs/1006.1300),
[Li's untwisting](https://arxiv.org/html/2611.04175v1),
and the [known rectangular rate](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf).
The underlying weighted/dice threshold is classical
([Trybuła](https://doi.org/10.4064/am-5-4-321-332));
the new claim is the finite integer menu and true rank
jump, not a priority claim about weighted extremal graphs.
The [released proof of the retained-rank shape transfer](https://github.com/Zer0codestuff/fast-matrix-multiplication/blob/4a6179454c56bdbad92ef077305676988100f4a5/results/golden-boundary-restrictions/README.md)
spells out the torus and one-mask cover used here.

Use the manifest and replay commands in the package README.

The exact checks certify the closed-junction solution lists,
incident slacks and hole budgets, sample integer menus away
from cutpoints, and Fibonacci microstep candidates. As in
the companion proofs, finite computations are not used to
extrapolate the eventual theorem.
