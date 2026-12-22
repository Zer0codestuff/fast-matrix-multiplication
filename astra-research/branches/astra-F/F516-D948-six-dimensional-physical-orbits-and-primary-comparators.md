# The six D948 coordinate directions survive physical equivalence

On the exact six-coordinate F507/F509 marked completion family, let \(P_{a,i}\) be the cyclic contraction at vertex a of exterior atom i. It is an invariant of the whole atom, so reciprocal rescaling of its three factors makes no difference. A physical gauge at that vertex acts by simultaneous conjugation of the \(P_{a,i}\). At the three vertices, respectively, the pair traces for zero-based pairs
\[
  (2,7),(6,13);\quad (1,29),(5,11);\quad (1,27),(0,30)
\]
are exactly the local coordinates \(x_a,y_a\). The check is direct in Q(x,y), comparing explicit D948 projector entries at all needed pairs. Thus physically equivalent ordered marked decompositions have exactly the same six coordinates. Removing the ordering or letting a physical symmetry permute vertex roles gives only finitely many relabelings, even if a candidate comparison does not fix a distinguished exterior subset. In particular a generic physical equivalence class accounts for finitely many parameter points, never a positive-dimensional subset. The parameter image in unordered physical equivalence classes has dimension six. Because rational split palette points are Zariski dense by F509, this is a genuinely six-dimensional source of inequivalent rational exact 48-term algorithms; it does not count rank48 as optimal.

Exact pair-trace replay: `f472-replay/verify_F516_D948_six_orbit_coordinates.py`. No local orbit identification beyond the finite-permutation argument is needed.

## Matched public primary references

- [Dumas–Pernet–Sedoglavic, arXiv:2506.13242](https://arxiv.org/abs/2506.13242) supplied the ordinary rational 48-product count. [Dumas–Pernet–Sedoglavic, arXiv:2603.18699](https://arxiv.org/abs/2603.18699) is the particular stable seed used here. These are provenance, not competitors on rank count.
- [Li–Wang–Hu, arXiv:2607.15069v2, Appendix A](https://arxiv.org/html/2607.15069v2#A1) already gives a one-parameter rational family and infinitely many inequivalent rank48 formulas. The distinction here is simultaneous independence of six *physical* marked-palette invariants and rational density, not the mere existence of infinitely many exact rational formulas.
- [Agarwal, arXiv:2609.13596](https://arxiv.org/abs/2609.13596) gives local rank and identifiability barriers for Li–Wang–Hu D(2), generic parts of their curve and specific component-open statements. These do not assert global rank48 optimality or classify the six-coordinate palette cover. They are relevant comparators for any proposed <=12-term local shortening.
- [Dumas–Pernet–Sedoglavic–Stapleton–Tichavský, arXiv:2609.12027v2](https://arxiv.org/abs/2609.12027) addresses addition/scaling cost and practical recursive implementations. The six-dimensional moduli and rational-density proof alone do not claim a circuit cost improvement.

The matched search found no result asserting the same six-dimensional exterior invariants plus multiquadratic/elliptic splitting cover. This is bounded prior-art checking, not an absolute priority assertion. All artifacts local.
