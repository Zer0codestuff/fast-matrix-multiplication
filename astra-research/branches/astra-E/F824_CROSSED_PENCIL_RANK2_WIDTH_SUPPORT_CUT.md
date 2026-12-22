# F824. Any paired two-plane cut with one genuine width-two side and full projected opposite cut

Private candidate extending F823. No unconditional full-width-eight bound. The cut class below can have one long-leg physical width span as large as four; it no longer assumes both planes live in the same native two-width core.

## 1. Statement

In a hypothetical length-24 geometric arc for full M_8, select two B-term cuts and two strictly disjoint C-term cuts. Assume the actual limiting B cut plane has physical width span W0 of dimension exactly two. Project the limiting C cut plane onto the restriction of its width covectors to W0. Assume this projection **is injective on the C cut plane** and its image has physical width span two on W0*. (A rank-two expanded natural overlap alone does not ensure the first condition.) Then the hypothetical arc is impossible. The same holds with B,C swapped. This is characteristic free and the disjoint term lines must be the actual Grassmann limits, not arbitrarily selected planes afterwards.

## 2. Core plus one-way crossed pencil

Choose a width complement to W0. After the cuts the tensor is the full untouched six-width module plus a 4×2×2 small core with crosses from its two inputs into the old outputs. This is literal: B kills only within W0, and the C cut plane is a graph from its pure two-plane on W0* to the complement, so eliminating it writes eliminated local output coordinates as linear forms in old outputs. In dual retained coordinates the small core has two 2-by-2 matrix planes P,Q, with short slices given by coefficient matrices Y Z^T for Y∈P, Z∈Q. Both planes have full width span: the annihilator of a full physical width-span cut cannot have width span one (then it is the entire physical two-space times a line, and the original cut would have width span one). Thus the tensor is concise in both small legs, for the same pairing reason as F823 §4.

If the A slice span has dimension at least three, concision supplies an invertible slice, and a 3-slice normalization I,X,Y has projected Koszul rank≥5 by noncommutativity as in F823. This holds on a nonempty open center locus, where the old six-width Koszul map is also invertible. The triangular cross does not affect the rank sum there; the total rank≥41 exceeds post-cut border 20. If the short dimension is≤2, the core is regular. Now prove its crosses into the old six widths are admissible, i.e. their Koszul map on every global scalar kernel column of the regular pencil lifts through the ordinary old native wedge. This is stronger than observing that the kernel can be lifted rationally off D.

For one fixed old width, a cross into its output position j has short pair carrier matrices Y_1 D_j,Y_2 D_j for the two basis elements of P, with D_j an arbitrary two-by-two matrix. Indeed the graph C coefficient chooses an arbitrary linear functional on the original local output coordinates, i.e. a two-by-two Z_j, with D_j=Z_j^T. Treat each old width separately. All basis changes below are short physical transformations and width gauges of the native tensor, together with the actual retained-plane bases.

## 3. Admissibility identity, all types

Write a=x11,b=x12,c=x21,d=x22 for the short matrix-unit basis. The native old wedge acts on two old input sections v_1,v_2 by

    (a∧v_1+c∧v_2, b∧v_1+d∧v_2).

Useful observations:

* If a cross kernel pair lies in the same input-row wedge line (a∧b on each output, or c∧d on each), it lifts: use only the corresponding old input and choose its two row coefficients independently.
* For arbitrary scalars P_j,R_j a paired output of the form P_j a∧b + R_j(a∧d−b∧c) also lifts. Take
     v_1 = −P_2 a + P_1 b − R_2 c + R_1 d,
     v_2 = −R_2 a + R_1 b .
  The two terms crossing the other output cancel exactly, in every characteristic. Negate the lift to cancel rather than reproduce the cross.

If P consists of singular matrices, it has common physical image (common width support one is impossible). Thus all its short images and kernels of the regular short pencil lie in the same physical input row, so the first observation covers all crosses.

Otherwise choose one invertible Y_1=I. If Q contains an invertible Z_1, normalize it independently to Z_1^T=I. Since the pure short span of I,Y_2,Z_2^T,Y_2 Z_2^T has dimension≤2, choose Y_2=Z_2^T=X nonscalar. A simultaneous conjugation brings X to either distinct-eigenvalue diagonals or one Jordan block over the algebraic closure. In the first case choose Y_1,Y_2 to be its two diagonal idempotents; each scalar input has fixed physical row, reducing to the first observation. In the Jordan case choose X=E12. Then the core row outputs are I∧q_1+b∧q_2 and b∧q_1, since X²=0. Its two global kernel sections are (0,b) and (b,I). For each j, write D_j=p a+q b+r c+s d, XD_j=r a+s b. The first kernel section yields XD_j∧b in the same input-row line. The second yields exactly

    D_j∧b + XD_j∧I = (p−s) a∧b + r(a∧d−b∧c).

Both lift by the observations.

If Q has no invertible element, full width span implies it has fixed physical output line. Choose that line first; the retained row basis covers both width covectors independently. Again bring X=Y_2 to diagonal idempotents or E12 via the stabilizer of Y_1=I, keeping the fixed-output condition. Diagonal idempotents give the first observation. For E12, the core row outputs are a∧q_1 and c∧q_1+a∧q_2. Its kernel sections are (0,a) and (a,c). With the same D_j notation, the first is again same-row and the second yields

    D_j∧a + XD_j∧c = −q a∧b − s(a∧d−b∧c),

so they lift. This exhausts the possibilities; the decompositions include scalar shifts and rescalings of the nonscalar X when choosing its Jordan basis.

## 4. F820 transfer with a crossed regular pencil instead of separate scalars

The same argument works for any regular pencil spectator with crosses whose map on its global O^r native kernel has old global lifts as above. Replace the scalar image resolution in F820 by the identical abstract resolution 0→O^r→Q^r→H_s→0 from F823. The spectator cokernels S_L,S_R are torsion-free and locally free away finitely many short centers. Vanishing of the connecting map (the admissibility just proved) identifies the actual left torsion with i_*L^t. On the right evaluation on the lifted kernel gives intermediate torsion-free image J_R between S_R and O(1)^r, with finite quotient, since outside the finite spectator centers the uncrossed kernel was already a subbundle. Snake lemma gives the same finite correction and enlarged normalized right Quot as F813. Exact classes therefore cancel, and all paired determinant comparisons take place off those centers.

At active width six, F820’s intrinsic two high old widths and arbitrary low major apply with no torus. The canonical low resolution is 0→O^r→Q^(8+r)→G_low^red→0 using the projected admissible lifts. This gives exactly the same Hom spanning and major Ext test; companion cross spill into high F_w is absorbed in its unrestricted high Hom. The compatible formal lift and contradiction with the generic direct term image remain valid. Thus this crossed regular two-term companion has border≥19+2=21 on top of width six. This exceeds the post-cut upper 20 in the remaining pencil case, proving §1.

No assertion is made if the projected opposite C cut plane loses rank, is supported on only one width, or neither cut plane has physical width span two. Coalescence remains a real limitation. This is private and should be audited independently before broader use.
