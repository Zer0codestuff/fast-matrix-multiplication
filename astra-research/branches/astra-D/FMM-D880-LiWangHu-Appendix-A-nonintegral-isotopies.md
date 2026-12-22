# D880 — The published Li–Wang–Hu DPS48 arc has no integral-factor representative

Li, Wang and Hu [arXiv:2607.15069v2](https://arxiv.org/abs/2607.15069v2), §6.4, propose trying to find integer solutions in the rational parameterized family printed in Appendix A, after noting a prior obstruction at their base point. Here is a parameter-independent negative answer **for that particular Appendix A family**; it does not exclude other 48-term families or rule out an integral rank-48 matrix multiplication scheme.

In the paper's original one-based labeling define
[
  I(T)=operatorname{Tr}(U_4V_{32}W_{32}),
       operatorname{Tr}(U_{32}V_4W_4).
]
In each slot 4 and 32, the product uses each of its three factors once. Therefore reciprocal per-slot scale changes, whose factor scales multiply to one, cancel exactly. A common physical sandwich transforms each cyclic product by conjugation, which leaves its trace invariant. Permutation of slots, cyclic permutation of the legs, and transposition/reversal of the order can be undone over the same base ring; if one of those makes a tape integral, undo it first and apply the labeled invariant. The obstruction is thus preserved by the paper's isotopy equivalence even though the displayed scalar uses specified labels.

Direct substitution of the two relevant Appendix A layer triples gives both traces equal to (-1/2) identically for every allowed parameter (	au
e0). Hence (I(T)=1/4). If the factors of an equivalent tape all belonged to (mathbb Z), their two matrix trace contractions and their product would be integers, contradiction. The same proof excludes integral factors over (mathbb Z_2) or any integral valuation ring in a characteristic-zero extension above 2: (1/4) has negative valuation. It also excludes factors over any prescribed subring of the coefficient field not containing (1/4). It does not claim that every possible rational specialization chart is an isotopy of this one.

An exact direct replay in the paper's original coordinates is verify_D880_LiWangHu_arc_nonintegral.py with verify-D880-LiWangHu-arc-nonintegral.json. It reads the pinned public Appendix arrays as inert rational expressions. D876 independently identifies the same Appendix family with the D858 rational arc, but that identification is not required for this arithmetic obstruction.
