# A412: 304,985,750 of all 304,985,751 four-helper choices certified

Fix the same 19-term A255 packet, rank 19 over F2. These five newly excluded quadruples have intrinsic binary rank 23 with the original packet. All old statements retain the fixed-packet scope; there is no global rank lower bound.

## General two-mode separator lemma

Let T be supported in U0×V0×W0 with rank r. Let H be supported in UH×V×WH, with UH∩U0=WH∩W0=0 and dim UH=dim WH=d. Suppose the V/V0 projection of H is concise in UH and WH. If rank H>d, then rank(T+H)≥r+d+1.

Proof: suppose at most r+d products. The outside-U subspace of the tensor has dimension d because H is concise there after the V quotient. Choose d decomposition U factors independent modulo U0 and project onto U0 along them. Also project W onto W0 along WH; the result is exactly T with at most r products. It must have exactly r; in a rank-minimal decomposition any collection of pairs of factors along two modes is linearly independent, otherwise a dependence lets absorb one product's third factor and delete it. Independence of projected U⊗W factors shows every surviving V factor lies in V0. The d deleted terms alone therefore give the V/V0 projection of H. Conciseness in both UH and WH forces their actual U and W factors to lie in UH and WH respectively: these factor spans have dimension at most d, while containing the stated d-dimensional tensor image. Their sum G is supported in UH×V×WH. After subtracting G the remaining tensor is T+H−G. Projecting W to W0 recovers T; independence of the V⊗projected-W factors forces all surviving U factors to lie in U0. Since H−G is in UH and U0∩UH=0, we get H=G, contradicting rank H>d. This proof works over any field.

For `[276,277,287,289]`, `[276,277,288,289]`, `[277,287,288,289]`, d=3, and the raw helper flattenings have ranks [3,4,3]. After quotienting by V0, they have ranks [3,2,3]. Their U and W factor spans meet the original spaces trivially, confirmed by original-space quotient ranks 3. Thus r=19,d=3 gives 23. A412 checks both ambient high-pivot and intrinsic transposed low-pivot flattenings.

## Two whole-family transports

For `[297,300,305,310]` and `[300,302,305,310]`, projection to old U deletes four terms, and projection to old W kills two raw helper directions and leaves precisely two possible additive slides. A410 finds 12 full-family isomorphisms into A403's certified shifted packets. Its independent backcheck applies invertible U and W maps to every original slice and checks the induced V action on both shift directions; it does not rely on matching a colour summary. Thus every pair of nonzero shift coefficients is covered by A403; cases of zero/single shifts are covered by A352. No 22-term initial decomposition survives.

Combining A361/A403/A409/A412 leaves only `[297,300,302,310]`, handled next via simultaneous projections and shared coefficients. See `FMM-A412-all-but-one-four-helper-certified.json`, `FMM-A410-four-helper-full-template-bridges.json`, and their scripts/logs.
