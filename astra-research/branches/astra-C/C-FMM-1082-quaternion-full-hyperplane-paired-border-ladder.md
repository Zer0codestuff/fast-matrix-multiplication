# C1082. Quaternion border staircase, with attribution of the seven-term upper

**Scope correction for C1075:** its small rational seven-product tape and regular Jacobian are verified, but a rational seven-product hyperplane restriction was already an immediate *logical consequence* of the classical rational Howell–Lafon eight-term algorithm and quaternion isotopy. The numerical certificate of Jain arXiv:2608.16649 is not needed to establish that existence; do not describe the C1075 witness as the first rational existence proof. It is an alternative small explicit formula with a verified full Jacobian.

Assume $K$ has characteristic different from two. For multiplication in a nonsplit quaternion division algebra $D/K$, the three natural tensors (full, one input hyperplane, that hyperplane plus one output line quotient) have respective ordinary and $K[[t]]$-formal border ranks
$$
 (8,\ 7,\ 6),
$$
whereas their geometric border ranks over an algebraic closure are respectively
$$
 (7,\ 6,\ 5).
$$
All hyperplanes and output lines are arbitrary over $K$ in the division-algebra case. A one-cut split comparison refers to a functional of matrix rank two, and the two-cut split comparison has physical overlap rank two for the simultaneous extension of the nonsplit pair. No residue-field extension is allowed on the $K$-formal side.

## Upper via choosing a cut that kills a real product, not numerical search

For any given length-eight exact tape over a division quaternion, take a nonzero second-input form of one term and restrict the second input to its kernel. This kills the chosen gate. By the perfect norm polar pairing, the kernel is $b^\perp=bD_0$ for some nonzero quaternion $b$ and pure-trace space $D_0$. The ordinary isotopy $(X,Y)=(x b^{-1},b y)$ transforms this restricted computation into $D\times D_0\to D$. Thus the classical eight-term upper (Howell–Lafon in the real/rational Hamilton case; [Lysikov](https://arxiv.org/abs/1206.5501) for any nonsplit quaternion in this characteristic) supplies the seven-term upper over the same base field. To move the cut to the other input use quaternion conjugation, which reverses products. The explicit C1075 six-plus-one formula is a distinct concrete implementation for Hamilton, not an attribution replacement.

For an additional output quotient by any nonzero $c$, the isotopy $X=cxb^{-1},Y=by$ and $Z=c z$ gives $D\times D_0\to D/K1$. It is the anisotropic ternary companion and has exact six by C1079. For full and one-cut formal lower, apply border substitution to two or one remaining rank-one term indices respectively; over $K[[t]]$ a primitive factor line gives an integral projection and a nonzero limiting line. The final normalized double cut is always the anisotropic companion of formal border six. Thus the original lower is eight or seven, respectively. Crucially, the analogous ordinary-upper operation cannot be used to drop *another term* below the six-term paired-cut bound of C1079.

## Geometric side and the one-cut comparator

Over the algebraic closure the quaternion splits and full multiplication is the ordinary $2\times2$ matrix multiplication tensor (geometric border seven). The trace-zero input hyperplane has a rank-two matrix functional. A standard Strassen term contains the removed trace and vanishes on the restriction, giving exact upper six. For a putative geometric border at most five of this one-cut tensor, border-substitute a single term line in the output. Because the first removed functional is invertible, its physical overlap with any nonzero output cut line is nonzero. E F825's even-width one-from-each-side bound at $t=2$ therefore makes this two-cut result geometric border at least $3t-1=5$, whereas at most four terms remain. Thus the one-cut geometric border is six.

For the simultaneous double cut of the division form, normalize by $b,c$ **before** extension as above; after extension this is the split trace-zero-to-mod-scalars companion. C1066 proves geometric border five, and the C1062 projected wedge rank-nine determinant supplies lower five. This explains the staircase without conflating field-rational limits with geometric secants.

The stabilization in the upper also shows that Jain's particular three-slice Hamilton restriction has rational seven products by direct restriction of Howell's tape, not just by the alternate C1075 construction or by numerical certification. Separate if externally cited: the exact ordinary Hamilton full rank8 is classical; the field-rational formal border statement uses C1079 and is a distinct mathematical assertion.
