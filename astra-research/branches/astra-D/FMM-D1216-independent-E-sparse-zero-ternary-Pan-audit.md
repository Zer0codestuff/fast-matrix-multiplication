# D1216 — independent structure audit of the zero-total sparse ternary Pan construction

Revision af4c3b15b4396ad6e9f4aec914a90a007951aa6b4588194ff8e3ec4540481aba,
sections 1–3 only. **Pass.** No large flattened tape replay or priority claim.

* The sparse chart has PWE = I by two 2×2 diagonal pairings per
  ordinary label: (−q)Wu = 1, (−q)Wv = uWu = 0, uWv = 1.
  Distinct ordinary labels pair off, and the two weighted marginals
  vanish. In the zero-total mechanism the all-ones vector spans
  the radical of the d−1 dimensional marginal hyperplane, so
  rank d−2 is a valid sharp ceiling on such a chart.
* I recomputed the ordered arc stencil before orbit division.
  Two-arc monomials vanish by the weighted marginal at the endpoint
  unique to the non-repeated arc; in a one-arc monomial the
  missing index sums to S=0. Only the eight desired forward
  traces survive the cyclic labeling, all with coefficient 1.
  This is an integral coefficient identity and thereafter an
  ordered bilinear algorithm over associative rings, not an
  assumption of cyclic invariance of trace on a noncommutative ring.
* Repeated words contribute w_j(D_i+S_ij) in each of the three legs
  expanded as one product, and analogously with i,j reversed.
  The two-D term for each of the three positions gives −2w_i via
  the marginal, the three-D term adds −w_i, and the restored
  all-equal aggregate +9w_i leaves +2w_i. The one-D terms
  remain. The orbit division is exact only at the integral
  coefficient-accounting level, before changing base rings.
* The edge m₀→p₀ forces both successor/predecessor arcs zero
  because E[p₀]=0 and P[:,m₀]=0. Its placement in a three-cycle
  is unique even if the remaining label equals an anchor.
  For symmetric distinct triples the available third labels are
  exactly the equally weighted ordinary labels. For mixed
  phases include the anchors, still zero total. These are
  disjoint deletions before the active orbit count. In the
  same-sign repeated block disjoint supports license
  F=wS+D and the expansion F⊗S⊗S + S⊗F⊗S + S⊗S⊗D;
  it reproduces the two cubic copies and all three D terms.
* Independent physical sparse support assembly at h=4 and 5
  confirms all four exact falling-factorial rows, including zero
  terms, disjoint fine layers, possible height-two collisions
  and no remaining non-ternary coefficient. Three ordinary
  pair labels plus one fresh row/column pair class suffice,
  so this is not interpolation of a finite count run.
  The ledger yields (64h³+204h²+320h)/3. In particular
  R(56)=73360, R(64)=106496, and the first exponent is <2.784
  by the integer comparison 73360^125 < 56^348.

Independent replay `verify_D1216_E_sparse_zero_pan_structure.py`;
receipt `86e518098ae534637b857b0355bdcdd53d1fa32e5faa710ad4dfd6e249ae2177`.
The conclusion concerns this fixed ternary-coefficient chart and
matched previous ternary constructions, not unrestricted ω or a
best-known unrestricted ring-rank comparison.
