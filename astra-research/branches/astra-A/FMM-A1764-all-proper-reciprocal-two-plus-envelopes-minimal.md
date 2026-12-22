# A1764 — All proper envelopes of the reciprocal two-plus model are now rank-tight

Scope: start from the physical 153-product tape FMM-A1725 at t_i=1. The model allows arbitrary width-preserving refactors inside already joined packets, at most two standard plus identities to join packets, and ordinary equal-ray flips/reductions thereafter. We compute envelope supersets by actual rational marginal intersections, deliberately allowing unrealizable contacts. **Every proper final envelope is rank-tight**: the sum of its literal products has ordinary characteristic-zero rank equal to their original count. The one full-153-product envelope is not closed. This is not a general rank lower bound for six-square multiplication and not a claim that the full envelope is physically reachable.

## Verified counts and scope of starts

A1725 gives 135 initial packets (123 singles, six pairs, six triples) with mutually disjoint marginal spans between distinct packets in each mode. A1733/A1763 confirm all packet ranks by exact flattening. A1726 covers one standard plus from any pair; all 72 nontrivial proper closures are tight by A1729/A1733.

A1730 produces 14,154 rational interaction candidates for two pluses. The candidate sources are:
* one nontrivial one-plus closure with a new attached packet, or contact with a closed outside pair;
* two nontrivial one-plus closures whose sets overlap or whose aggregate marginal spans meet;
* two distinct trivial two-packet closures meeting for the first time, detected by a minimal four-packet marginal circuit.

To verify why these suffice, compare the static closures of the two first plus endpoints when considered separately. If they share an earlier packet, an attached start sees it. If they are disjoint, a first interaction is a marginal intersection of the aggregates. For two trivial pair closures it can involve four packets, but any circuit involving only three would already enlarge one of the pairs separately, contradicting triviality. If two trivial pairs overlap, either there is a three-packet marginal circuit that enlarges one of their pair closures or their union is directly separated in every mode; no new shortened tensor results from the latter. Disjoint families with no marginal interaction remain independent and may be compared separately. This covers the stated static model; it does not assert completeness for inverse reductions or other transformations increasing width in ways not modeled by the two pluses.

A1730 enumerates minimal-four candidates using rational packet bases, their disjoint projective reductions modulo 3, and colliding nonzero pair sums. A rational dependency must remain a dependency modulo 3 among the full concatenated matrices, with each packet basis maintaining its rank. If its reduced support is only three packets, its fourth is included by extending that modular triple before rational confirmation. Every candidate intersection is tested in Q. The later exact closure result uses no false modular contact.

A1759 processes all 14,154 starts and finds 7,162 distinct final rational envelopes; 4,977 starts map to the full 135-packet envelope. This supersedes both the earlier 5,312 intermediate count and the larger 12,361 count of starts mapping to a full *overcover*. For each aggregate A1759 takes its actual rational row-reduced marginal bases; where their denominators are units modulo 3, a modular independence test can certify noncontact. When a modular test is ambiguous (or a denominator fails), exact residual-rank testing decides. All actual contacts are added and the process stops only at saturation. In all proper cases the final packet count is at most 13, not the misleading larger values from intermediate modular overreach.

## Independent rank accounting of every proper envelope

A1763 replays all 7,161 proper envelopes using an alternate exact rank engine. It first verifies rank-one scalar removals with two independent opposite marginal isolations. It then verifies disjointness in *all* three modes before treating a separated packet as a direct summand, with rank ≤3 by exact flattening; small concise direct-sum additivity is the published Buczyński–Postinghel–Rupniewski theorem (https://arxiv.org/abs/1902.06582). Each remaining literal tensor belongs to one of:
```
0 terms: 1 distinct (empty);
5 terms: 6 distinct;
7 terms: 3 distinct;
11 terms: 12 distinct;
14 terms: 3 distinct.
```
All have their exact original rank by the independent rational commutator/flattening witnesses A1763 and the literal certificates A1729 and A1753 where applicable. These ranks restore every charged peel exactly. Because a rank improvement on any internal subset would improve the sum of the whole same envelope, the proper-envelope obstruction is also valid when actual reachability is only a smaller subset.

The only remaining two-plus possibility in this static model is the full enclosing branch. It includes 754 minimal-four interaction starts by itself. A1731 and A1758 established genuinely realized formulas and searched local orbits, but did not show a complete physical traversal of that branch or find rank 152. A high-value next step is a constructive change of seed/topology (more than two pluses, new contact family, or a full-branch physical cascade), rather than revisiting the many already certified small cores.

A1759 output SHA-256 `86861cd7e1fe6a64189804668e3937b4f726f3a2ded33544d9c72ecd11eebc66`. A1763 independent rank replay SHA-256 `4e305d20a198d92dd4f1dc4c369c92d83078ca8c7f8132b95f8d890a65288af4`.
