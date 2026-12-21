# December 21, 2026 prior-art gate

Searched arXiv, GitHub, ECCC, and 2025–2026 author preprints before
selecting the endpoint strategy and again after obtaining (2)–(3).
Exact query families: thin matrix multiplication geometric border rank
square-root lower; finite thin border-rank additive term; n²/log n
matrix multiplication rank; border substitution asymptotic rank and
coordinate masks; latest rectangular exponent and endpoint. No
matching finite additive ordinary endpoint lower was found in the
primary sources located.

* Przemysław Uznański, [Thin Matrix Multiplication in O(N²) Time,
  December 16](https://github.com/izulin/thinmatmul), Theorems 1.1,
  1.3–1.4. For any fixed subcritical width exponent exact leading
  product constant is one; at the full square-root width geometric
  border upper is (2+o(1))N². This is not contradicted or improved
  as an upper bound. The same paper's exact threshold work remains
  N^(2+o(1)); no exact circuit is supplied here.
* Virginia Vassilevska Williams, [The exponents for rectangular
  matrix multiplication are also tight](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf),
  Theorem 1, and [official formalization scope](https://github.com/openai/math/blob/main/lean/docs/107.md).
  This is the full curved exponent input. At the unmodified thin
  threshold it gives only the N² leading lower bound. Our improvement
  applies it after a finite border substitution. In the standard
  exponent notation homogeneity allows the logged fixed dimensions
  used here; the tensor-power limit does not hide an N-dependent
  prefactor.
* J. M. Landsberg and M. Michałek, [IMRN 2018,
  DOI 10.1093/imrn/rnx025](https://doi.org/10.1093/imrn/rnx025),
  Propositions 1.1 and Theorem 1.2. The substitution inequality is their
  tool; their explicit thin-format Koszul bounds do not give the
  claimed scale (at K~sqrt N their stated 2NK bound is even below
  the largest flattening). The all-field compactness argument is
  included.
* Local independently checked `thin-exterior-gap-review/PROOF.md`
  (Ultra6) gets N²+(1−o(1))NK via explicit projected Koszul; its
  `thin-substitution-ceiling-review/README.md` limits terminal one
  Koszul with arbitrary substitutions to N²+NK+K(K+4). The present
  terminal test is nonlinear asymptotic rank, outside that ceiling.
* Local independently checked `sharp-residual-catalytic-review/PROOF.md`
  (Ultra5) supplies dimension-clipped masked asymptotic rank. We credit
  its returned-label construction, include a self-contained replay
  of the part needed, and use monotonicity of geometric border rank.
  Its statement is a one-sided correction-cost law, not the ordinary
  ambient lower in this package.
* [Optimal Bilinear Complexity for Thin Rectangular Matrix
  Multiplication](https://arxiv.org/abs/2612.07975), Keewoo Lee,
  concerns upper bounds for truly thin widths; [Exact Rank of the
  One-Layer Boundary of Matrix Multiplication](https://arxiv.org/abs/2612.09548)
  concerns a different support-deletion tensor and exact rank.
  Neither is a lower bound for the ordinary endpoint addressed here.
* [Bini–Capovani–Lotti–Romani](https://doi.org/10.1016/0020-0190(79)90113-3)
  supplies standard asymptotic exactification. [Alman–Li,
  Asymptotic Rank Speedup Theorems, Revisited](https://arxiv.org/abs/2605.21738)
  studies asymptotic upper bounds, not finite ambient lower bounds via
  balanced surviving masks.

Priority wording is deliberately limited: this is a stronger verified
secondary lower than the cited constructions, not a claim that the
literature search is exhaustive.
