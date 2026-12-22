# C1120. The (6,1) profile fails when transverse bend depth exceeds eight times its largest core gap

For the common actual multiheaded profile \((6,1)\) of C1107/C1119, let \(D_{\max}\) be the largest valuation of a scalar-level difference between distinct core sites, identical across modes. In the notation of C1093, **\(r>8D_{\max}\) is impossible**. No restriction on approximation error order \(m>0\). The remaining \((6,1)\) chart may have \(r\le8D_{\max}\); all-monoheaded arcs are separate. The proof uses two exact low cuts to construct regular projective alignment maps even though a single anchored core matrix need not be a unit.

## 1. Alignment of four core terms, with a second omitted term estimated

Use the normalization of C1119: singleton \(s\) heads all 1, all core heads common \(p\ne1\), pair gap tables and leading gap units match. Work in the scaled \(0,0,r,r\) coefficient charts; assumed exact trace limit on physical axes up to the regular grade-preserving shears already used. Weighted terms \(\mu_i\) have exactly their six-site Lagrange pole valuations, and \(\mu_s\) is a unit. Every core triple has regular first and second divided columns, with their three Newton residues independent, and these three plus the singleton column are a unit basis (\(\eta=0\) in C1107).

Choose a core anchor \(k\), and another core label \(l\ne k\). Set \(J=Q\setminus\{k,l\}\), four remaining core indices. In each mode write \(g_a=t_a-t_{a,k}\). Define the exact Laurent maps \(G_B,G_C\) by
\[
  G_B b_i=\rho_i a_i,\quad \rho_i=g_B(b_i)/g_A(a_i),\quad i\in J,
\]
and the analogous for \(C\). Their determinants are units in valuation, since \(\rho_i\) are units and the J determinants have exactly matching Vandermonde valuations. Also \(g_A G_B=g_B,\ g_A G_C=g_C\) exactly on a basis.

Here is why \(G_B\) is regular, despite possible small denominators in the particular core four-column basis. C1119's calibrated reciprocal charts imply that for an \(O\)-defined fractional linear map \(\phi\) with denominators and derivative units on the core residue level,
\[
 t_{B,i}=\phi(t_{A,i})+O(\varepsilon^r),\qquad
 (t_{B,i}-t_{B,k})-(\phi(t_{A,i})-\phi(t_{A,k}))
         =O(\varepsilon^{r+d(i,k)}).
\]
For the second inequality, apply reciprocal conversion to the affine calibration of \(\rho_{a,i}=1/(t_{a,i}-t_{a,s})\). The origin is chosen by one actual core site, so all additive calibration errors are \(O(\varepsilon^r)\); their differences have the indicated extra order, and reciprocal differences introduce only unit denominators and an additional error term already containing the level gap. Therefore \(\rho_i\) agrees mod \(\varepsilon^r\) with the regular rational divided difference of \(\phi\) at \(t_{A,i},t_{A,k}\).

Choose any three of J. On them each coordinate of \(a_i\) is represented by a degree-two interpolation polynomial with coefficients in \(O\), by regular first and second differences. The values \(\rho_i a_i\), expressed in the \(t_{B,i}\) variable using the inverse regular fractional map \(\phi^{-1}\), agree mod \(\varepsilon^r\) with a regular rational function with unit denominators. Its divided differences up to second order are integral (use the product/quotient difference identities, or common denominators). Differences of the residue error cost at most \(2D_{\max}\) by the Lagrange divided-difference formula. Thus \(G_B\) maps the three selected \(B\) Newton vectors to integral vectors since \(r>2D_{\max}\).

For a fourth basis vector, contract the scaled tape with the two low roots \(k\) in \(A\), \(l\) in \(C\), leaving the full mode \(B\). Only \(J\) and singleton \(s\) contribute. The vector is \(O(\varepsilon^r)\), and its singleton coefficient is a unit. Hence the negative of its four J-terms divided by its singleton coefficient is \(\widehat b_s=b_s+O(\varepsilon^r)\). Applying \(G_B\) exactly to this linear combination just changes the \(A\)-root evaluations to the \(B\)-root evaluations. The analogous contraction with roots \(k\) in \(B\), \(l\) in \(C\) gives
\[
             G_B\widehat b_s=
       \frac{g_B(b_s)}{g_A(a_s)}a_s+O(\varepsilon^r).
\]
The three chosen Newton columns together with \(\widehat b_s\) are a unit basis. Therefore \(G_B\) is integral and invertible, and the same displayed congruence holds for \(b_s\) itself. The argument for \(G_C\) is identical with the low-root roles exchanged.

Repeat with a different second omission \(l'\) while holding anchor \(k\). The two maps agree **exactly** on the three common core columns and hence on their three Newton vectors. They agree modulo \(\varepsilon^r\) on the singleton, with the same leading scalar ratio independent of the second omission. The unit basis of these four vectors gives that the two maps differ by \(O(\varepsilon^r)\). In particular the originally second-omitted term \(l\), which is precisely aligned by the other map, is aligned by the original map modulo \(\varepsilon^r\):
\[
 G_B b_l-\frac{g_B(b_l)}{g_A(a_l)}a_l=O(\varepsilon^r),
\]
and similarly for C. Matching all five core terms to this precision does not require the entire six-site frame to be the evaluation order.

## 2. Anchored symmetry to order r-4 Dmax and the alternating contradiction

Set \(s_0=r-4D_{\max}\). For the gauged tensor, with the common exact low anchor \(g_A\) placed in any one of the three slots, the resulting two-leg tensors are mutually symmetric up to \(O(\varepsilon^{s_0})\), including interchange of the other two slots. Indeed the four J terms contribute exactly symmetric quantities once their unit scale factors are included, and the term \(k\) contributes zero by the exact covector identities. The singleton defect is \(O(\varepsilon^r)\) and its weight is a unit. The other omitted term \(l\) has gauge defect \(O(\varepsilon^r)\); its scalar weight valuation is minus the sum of five gaps, but the anchor adds the gap \(d(l,k)\) in every role, leaving at most four gaps of negative valuation. This proves the \(O(\varepsilon^{s_0})\) congruence.

The same fact shows that \(G_B^{\mathsf T}\) and \(G_C^{\mathsf T}\) take any low input to a low one plus a high spill \(O(\varepsilon^{s_0})\). For clarity, compare the actual one-low contracted cross matrices in the original frames: after applying \(G_B\) to \(M_A^{BC}\) with low \(g_A\), it agrees with \(M_B^{AC}\) with low \(g_B\) to order \(s_0\) (the same per-term argument without transforming \(C\)). Both are regular, their low-high blocks \(O(\varepsilon^r)\), and their high-high residue blocks are the invertible field pairings for the corresponding physical low inputs. The upper-right block equality and invertibility of the high-high block force the above spill bound. These high-high blocks also show that the induced maps on the high quotients at residue multiply by the ratios of the respective low anchor field inputs, exactly as C1104. In the fixed common \(p,1\) chart all anchor residues are the same; thus these ratios are 1. On low residues the maps are likewise the identity under the physical identifications: the four matched core columns map their common head \(p\) to itself because common leading gap units make \(\rho_i\bmod\varepsilon=1\), and the singleton maps to itself since its limiting anchor ratios are 1. These two low head lines are a basis.

Evaluate the full alternator on the common anchor \(g_A\), a second independent low variable \(m\), and a high variable \(z\). In the gauged tape its J terms vanish; k vanishes exactly. The singleton wedge is \(O(\varepsilon^{2r})\); the \(l\)-term wedge is \(O(\varepsilon^{2r})\) before its at-most-\(5D_{\max}\) scalar pole, hence contributes at order strictly greater than \(r\) under \(r>8D_{\max}\).

To compute the order-\(r\) coefficient from the target, remove the \(O(\varepsilon^{s_0})\) high spill of the second low input separately in each role. Because the gauges are integral invertible, each such physical spill pulls back to an argument of the same order. For this fixed role, pair the two placements of the exact anchor and the high input among the other roles: the difference of those contracted bilinear forms is \(O(\varepsilon^{s_0})\) by the anchored symmetry just proved. Thus that spill contributes only \(O(\varepsilon^{2s_0})\), strictly higher than \(r\). A low component of the transformed high argument contributes to the all-low block after this removal and hence \(O(\varepsilon^{2r})\). The anchor stays exactly low in every role, so no regularity of an earlier unanchored all-high block is assumed in this calculation.

The remaining order-\(r\) coefficient is the standard division trace alternator on the physical low-low-high grade with identical residue maps. It equals \(\lambda(z(x\partial y+y\partial x))\) for the nonzero anchor low field input \(x\), with \(y\) arbitrary low and \(z\) arbitrary high. Choose \(y/x\notin K\) and then \(z\) using nondegeneracy. This is nonzero, contradicting the termwise estimate. The strict depth hypothesis is used only for the interpolation bound and to put the two spill/error exponents beyond order \(r\); this note does not show it is automatic for (6,1).
