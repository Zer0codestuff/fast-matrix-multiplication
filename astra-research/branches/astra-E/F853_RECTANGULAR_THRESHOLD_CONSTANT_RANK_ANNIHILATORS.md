# F853. At the rectangular one-pole threshold, maximal terms must occupy large long spans

Private extension of F851. At saturation r=(a+b−1)t with maximal scalar pole P=m, let L_B and L_C be the linear spans of the leading primitive long factors of ONLY the maximal-pole terms (h of them). Work over the algebraic closure as usual. Then

    L_B^⊥ ⊂ (k^b)^*⊗(k^t)^* and L_C^⊥ ⊂ (k^a)^*⊗k^t
    consist only of zero and matrices of full physical row rank.
    h >= dim L_B + dim L_C
      >= (a+b−2)t + min(t,b−1) + min(t,a−1).

In particular, P=m at a saturated rectangular arc requires t>=a+b−2 (since a,b≥2); for t=a+b−2 it requires all r poles maximal. For t≥max(a,b) the two annihilator dimensions are at most t−b+1 and t−a+1. These scoped necessary conditions are in addition to the F851 threshold small-core decomposition, but many small rectangular formats already have stronger rank lower bounds. No general assertion for P>m or definite new rank number.

## 1. Surjective projected spans for EVERY pivot line

Fix any physical line kb in the long-input short channel k^b, not necessarily a head of one of the maximum-pole terms. Choose a linear functional α nonzero on that line and on EVERY short-head line in that factor. This is possible over the algebraic closure as a finite union of proper hyperplanes cannot fill the dual. Choose the first basis vector on kb, normalized by α, and select all remaining basis vectors in ker α. On the other physical short leg choose any analogous basis with first-coordinate test nonzero on every short head. The common pivot entry is then a unit in every primitive short matrix because its residue is rank one by F851. Importantly the first basis LINE and its dual pivot functional are chosen independently up to evaluation nonzero.

Use F851 §3 in these coordinates. The leading exact smaller tensor arises using the lower-channel projections of the maximal-pole B_i and C_i. By ordinary concision of this smaller matrix multiplication tensor, those vectors must span the whole retained lower long legs. On the chosen B leg this is exactly surjectivity of L_B onto (k^b/kb)⊗k^t. This holds for EVERY first line kb; similarly for C. Hence the annihilator of L_B has no nonzero matrix killing any nonzero physical vector. That is exactly the asserted full physical row rank.

The determinantal variety of row rank at most b−1 in the b×t space has codimension t−b+1 for t≥b. Any projective subspace disjoint from it has vector dimension at most that codimension by the projective dimension theorem. If t<b all matrices have rank<b and the annihilator must vanish. So dim L_B≥bt−max(0,t−b+1)=(b−1)t+min(t,b−1), and similarly for C.

## 2. Maximal labels carry two orthogonal full spans

Take a short linear functional nonzero on every primitive short residue of the h maximal-pole terms. The ε^(−m) coefficient of this tensor slice vanishes, and is exactly the sum of b_i^0⊗c_i^0 with nonzero scalar weights η_i^0 a_i^0(X). Thus the row spaces of the two literal long-factor coefficient matrices in the h label columns are orthogonal under a nondegenerate diagonal pairing. Their ranks are precisely dim L_B and dim L_C, so the claimed inequality follows.

Finally min(t,b−1)+min(t,a−1)>t whenever t<a+b−2: if both minima are below t their sum is a+b−2; otherwise one equals t and the other is positive. Since h≤(a+b−1)t this eliminates P=m in that regime. At t=a+b−2 the minima sum t, so h=r is forced. No lower bound is inferred for an arbitrary pole order, and the argument genuinely uses all physical pivot lines rather than one arbitrary chart.
