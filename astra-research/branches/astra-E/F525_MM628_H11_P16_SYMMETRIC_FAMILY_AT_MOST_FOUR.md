# The h=11,p_Z=16 scalar-quotient chart has at most four symmetric controls

Hypothetical exact rational R69 for ⟨6,2,8⟩ in the original orientation. Impose full crossed dimension h=11 and p_Z=dim D Z=16. This is a further restriction on one remaining chart after F521; no rank70 conclusion.

Here W0=P_Z/Z has dimension5 and extended Yang (F518) gives H_Z≤18. A full physical scalar Hessian yields a symmetric family S={F(y):y∈Z}⊂Sym_5 containing I after constant bases, by the same moment normalization as F519. After removing the alternating ten-space the symmetric commutator span
    C = span{[T,M] : T∈S, M alternating}
has dimension ≤8.

For any generic v, project C modulo v in both symmetric coordinates. Using the commutators with M=v∧x, this projected span contains E_v⊙(k^5/kv), where E_v is the image of S v in the quotient. If E_v has dimension at least3, these symmetric products have dimension at least 4·3−choose(3,2)=9, contradiction. Thus rank of evaluation T↦Tv is at most three for generic v (and therefore everywhere).

Let a be its generic rank (≤3), choose nonisotropic generic v, and write W_v=S v, containing v. The kernel K_v of evaluation comprises matrices T with Tv=0. For every such T and any x, Tx must belong to W_v, by first-order bounded rank: fix a basis of a independent evaluated columns at v, augment by the zero column at v corresponding to T, and expand an (a+1)-minor at v+εx. Its linear coefficient detects any Tx outside W_v. Symmetry gives Tx⊥v, so every T∈K_v is supported on the (a−1)-space E'_v=W_v∩v^⊥ (in symmetric-tensor terms, image in E'_v implies T∈Sym² E'_v).

If dim S≥5, this forces a=3, since for a≤2 the kernel contributes at most one independent symmetric tensor and dim S≤3. Moreover K_v has at least two independent matrices supported on the fixed 2-plane E'_v. Their evaluations at generic w span E'_v. Indeed if two independent symmetric maps supported there were pointwise proportional, they either are constant multiples (if either has rank2), or have the same fixed image ray (where symmetry forces proportionality as well). Since v was fixed generically, S w thus contains E'_v and w at generic w, and S w=w k+E'_v by the evaluation cap.

For each T in S and generic w, this implies T w modulo E'_v is proportional to w modulo E'_v. By closedness it holds as a polynomial dependence identity for all w. The identity quotient map has rank3; elementary pointwise proportionality then gives a constant λ_T with im(T−λ_T I)⊂E'_v. As T is symmetric, S⊂kI+Sym² E'_v has dimension≤4, contradiction. Thus dim S≤4 as claimed; equivalently the common extended quotient kernel within Z has dimension at least 7.

A scalar-only family is already impossible (the diagonal invariance and fixed right-subspace contradiction from F518, even sooner by physical product growth when appropriate). Cases with two, three, or four independent controls remain, and other values of p_Z for h=11 are not covered.
