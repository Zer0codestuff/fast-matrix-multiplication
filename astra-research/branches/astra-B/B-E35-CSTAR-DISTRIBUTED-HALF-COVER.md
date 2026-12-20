# Distributed half-colour covers of the unwanted P trace

All modes are thin (P+Q=0), so the three-edge core is the
sum of the D and P vertex traces. One need not impose P=0
on all outgoing arcs of one temporal mode. It is enough
that every monomial of the P trace has at least one of its
three factors identically zero.

Let J_plus and J_minus partition the m names. Impose:
- P_A(i,j)=0 for j in J_plus, all i;
- P_B(j,k)=0 for j in J_minus, all k;
- C is thin only.

Then every P-trace monomial uses precisely one half constraint
on the common intermediate name j. The entire core is one
projected D multiplication. This splits a minimum P cover:
there are m(m−1)(m−2) ordered P-trace monomials, and each
eligible half constraint deletes exactly m−2 of them. Thus any
complete cover needs at least m(m−1) such constraints in total,
attained both by the global half and the split cover. This
is a support/incidence fact, not a rank lower bound.

For a fixed arrow e=(i,j), let q_e be the number of modes whose
P_e is not constrained to zero. The outgoing repeat price is at
most C(q_e,2). The incoming price is **not** governed by q_e:
it counts the modes Z with at least one unconstrained P_Z(w,i)
for a closing third label w. Call this count t_e. The edge
receivers merge in q_e phases. The DDD same-edge correction can
be deposited in any one live (D,D) incoming term, or one new
local product if none survives. If q_e=3 the same-edge PPP term
uses an outgoing product. Thus count
C(q_e,2)+t_e−q_e+[t_e=0] net, relative to available receiver reserves.

For the split on the complete graph, t_e is
1 + [i in J_minus] + [J_plus \ {i,j} is nonempty].
In particular if |J_plus|≥3 its total net cost is
2m(m−1)−|J_plus|(|J_plus|−1), not the uniform half cost m(m−1).
All these are nonlocal neighbor counts, not counts of the
number of half restrictions on the repeated arc alone.

Physical geometry (next replay): A needs all m selected row
sums and a column flag of m thin rays, widened by one upper
ray for each column j in J_plus. B uses m thin rays in all
selected rows, and its wider 2m paired flag only in rows
j in J_minus. C stays thin. On the shared A/B axis, the m
B-row directions pair nontrivially with exactly the |J_plus|
column upgrade directions, so using those B-row coordinates
for the shared slots preserves the required B row flag.
The other axes have the previously proved ordinary thin/wide
paired compatibility. This geometry is different from three
generic rectangular masks. No frontier claim follows without
an explicit matched physical projection.

## Complete minimum-cover classification for m≥5

A minimum Boolean cover has one and only one deleted factor per
ordered triple of distinct names, so its indicators satisfy
`f(i,j)+g(j,k)+h(k,i)=1`. Every such Boolean cover is one of
the following, up to cyclic leg permutation:

1. One entire leg is half.
2. One shared-vertex split, as above.
3. For an exceptional name x, A is half on edges avoiding x,
   B is half on arrows leaving x, and C is half on arrows
   entering x. This is the **exceptional-star cover**.

Proof. Compare the equation with j and j' for any i,k outside
{j,j'} with i≠k. Then f(i,j)−f(i,j') equals
g(j',k)−g(j,k). These differences are constant: the bipartite
graph on the remaining m−2 labels with its diagonal removed is
connected for m−2≥3. Three-column telescoping produces an
additive column potential; rotating does the same for all
pairs. The original equation then forces each variable's two
univariate potentials to agree up to a constant (fix two other
distinct labels while changing that variable). Consequently
the functions have forms c0+p_i−q_j, c1+q_j−r_k,
c2+r_k−p_i, with c0+c1+c2=1.

Every nonconstant potential has exactly two integer levels
separated by 1: take two rows and compare in a column different
from both. With no varying potentials the cover is entirely
in one leg; with one, the other variable is precisely a
shared-vertex selector. If both potentials of one Boolean
difference vary, its three potential difference levels force
one extreme never to occur off diagonal. This is possible only
when the two extremizing sets are both the singleton of the
**same** exceptional coordinate x. Their minority levels
are opposite. Three potentials varying would require
opposite minority levels around an odd cycle, impossible.
With two varying potentials, the joint difference is either
the non-star indicator or its complement. The complement
is inconsistent: on three distinct nonstar marks the two
univariate functions are both 1, while their joint off-diagonal
leg contributes 0. The non-star case gives exactly the two
star arms in (3).

There are therefore (3+3(2^m-2)+3m) such minimum covers
for m≥5. The local script certify_E35_minimum_distributed_half_covers.py
independently enumerates the Boolean-potential solutions at
m=5 and m=6, checking their exact types/counts.

The exceptional-star cover places exactly one half constraint
on each directed edge, but the costs are not the uniform-half
cost: nearby incoming arcs may use a different mode. On an
arrow avoiding x all three incoming terms survive, while on
a star arm exactly two survive. Attaching the DDD remainder
to a surviving B-incoming term gives (2(m-1)^2) net additions
and merges on a complete graph. The original unconditional
existence of a single D core remains the same. The resulting
local flag geometry remains an alternative to global half,
not a guaranteed repeat saving.

At d8,m5 the exceptional-star physical chart is exact. The raw
physical replay before selecting this optimal same-edge receiver
used 80 new repeat terms, 80 existing edge updates and a
60-product elementary core; after the same exact compressor
2,372 vs 2,400. Both verify all 21,381,376 coefficients and three
blocks. The refined phase choice pays at most 72 new repeat
terms before compression at this same size.
