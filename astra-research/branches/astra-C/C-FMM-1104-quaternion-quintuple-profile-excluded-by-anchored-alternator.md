# C1104. The remaining multiheaded three-cluster profile is impossible

For a characteristic-two division quaternion seven-term formal approximation in C1093's multiheaded regime, the common residue partition cannot be \((5,1,1)\). Together with C1092 and C1094–C1099, **any arc with at least two actual residue heads in every role must have exactly two common clusters**. C1102 says mixed mono/multi-headed charts have at most two common first-splitting levels; all-monoheaded charts remain open. No full formal rank eight claim.

The proof avoids the apparent need for a common rank-five algebra on the quintuple: regular cross matrices align four terms on the quintuple exactly, and the fifth term is annihilated in *all* aligned roles by one low argument of the alternator.

## 1. The residue correspondence of head lines is a field multiplication

In C1093's notation \(R_i^a=1/(1+u t_i^a)\) on residue levels, \(z_i\) is a nonconstant affine function of \(R_i^a\) in every role. Thus \(R_i^b=\alpha R_i^a+\zeta\) for fixed \(\alpha\in F^\times,\zeta\in F\). The affine conic equation for both roles is \(R^2=\pi_0(R)\), where \(\pi_0(x+uy)=x\). Substitute \(R'=\alpha R+\zeta\): on the first conic its equation becomes an affine **K-linear** constraint
\[
  \alpha^2\pi_0(R)+\pi_0(\alpha R)+\zeta^2+\pi_0(\zeta)=0.
\]
There are three distinct residue levels, and any line meets this conic in at most two points (the leading quadratic coefficient along a nonzero direction in \(F\) is its nonzero square). Hence the constraint is identically zero. Writing \(\alpha=\alpha_0+u\alpha_1\), the coefficient of the \(u\)-coordinate first gives \(\alpha_1=0\), then \(\alpha_0^2+\alpha_0=0\). Thus \(\alpha=1\), \(\zeta^2=\pi_0(\zeta)\).

Translation of \(R\) on this conic is exactly projective field multiplication on the underlying coefficient head \(a=1+ut\). Indeed if \(\zeta\ne0\), set \(h=u/\zeta\), whose \(u\)-coordinate is 1 by the conic equation; for zero translation take \(h=1\). If \(h=h_0+u h_1\), normalize \(ha\) by its nonzero first coordinate \(h_0+u^2 h_1 t\). The reciprocal of the normalized representative is
\[
 \frac{h_0+u^2 h_1 t}{h(1+ut)}
 =R+\frac{u h_1}{h}.
\]
This is \(R+\zeta\). Therefore the head lines in any two roles correspond via one fixed field multiplier \(h\) (not just some projectivity of the finite set of levels).

## 2. Anchored cross matrices are regular units

Use C1103: scaled singleton weights are units, and on the quintuple \(Q\), \(\nu(\mu_i)=-\sum_{j\in Q\setminus i}d(i,j)\) with common gaps. Every scaled four-column determinant within \(Q\) has valuation exactly its Vandermonde sum. Work with scaled coefficient frames \(A,B,C\), low rows \(1,t\), and designation of the complementary high coordinates as in C1092. Within each scaled mode subtract a regular low-to-high shear so that the two **singleton columns have exactly zero high coordinates**: their two low parts form a unit \(2\times2\) basis. On variables this leaves the low subspace exactly fixed. It changes no graded assertions: a high variable may acquire a low spill, and a block with two lows is \(O(\varepsilon^r)\), one with all lows is \(O(\varepsilon^{2r})\); one-low/two-high blocks retain the division field form at order zero.

Pick any quintuple index \(k\), let \(J=Q\setminus k\). In each role define the exact low covector \(g_A= t_A-t_{A,k}\) (and \(g_B,g_C\)). Denote
\[
 M_B^{AC}=\sum_{i\in J}\mu_i g_B(b_i)a_i c_i^{\mathsf T},\quad
 M_A^{BC}=\sum_{i\in J}\mu_i g_A(a_i)b_i c_i^{\mathsf T},
\]
and use analogous notation on the other modes. These matrices are integral: contracting the scaled tensor with a low variable gives a regular two-leg matrix; the \(k\)-term vanishes, and subtraction of the two singleton contributions is regular. They are all invertible over \(O\): for \(i\in J\),
\(\nu(\mu_i g_B(b_i))=-\sum_{j\in J\setminus i}d(i,j)\) and analogously for every contraction role. The two four-column determinants therefore exactly cancel the total weight valuation. The high-high block at residue is the division field pairing \(\lambda(x_B uv)\) with \(x_B\in F^\times\) the physical low \(j\)-coefficient of \(g_B\). Off-diagonal low/high blocks are \(O(\varepsilon^r)\); the low-low block agrees modulo \(\varepsilon^{2r}\) with the negative of the two removed singleton dyads, with their contraction scalars of unit valuation. This follows from the grade counts on the original tensor; singleton columns have no high component.

Align the other coefficient roles to \(A\) by
\[
  G_B=M_B^{AC}(M_A^{BC})^{-1},\qquad
  G_C=M_C^{AB}(M_A^{CB})^{-1}.
\]
These are regular invertible matrices with off-diagonal low/high blocks \(O(\varepsilon^r)\). Factor through the four surviving columns to obtain for \(i\in J\)
\[
   G_B b_i=\frac{g_B(b_i)}{g_A(a_i)}a_i,\qquad
   G_C c_i=\frac{g_C(c_i)}{g_A(a_i)}a_i.
\]
In particular \(g_A G_B=g_B,\ g_A G_C=g_C\) exactly by checking a basis of four \(B,C\) columns. Hence **all three aligned vectors at the omitted index \(k\) are annihilated by \(g_A\)**.

The singleton columns align projectively modulo \(\varepsilon^r\) as well: low-low matrix identities modulo \(\varepsilon^r\) reduce to the two singleton dyads with their respective weights and \(g\)-values. The two singleton low columns in the common opposite role form an integral basis, so \(G_B b_s\equiv [g_B(b_s)/g_A(a_s)]a_s\bmod\varepsilon^r\) and similarly for \(t,C\); off-diagonal blocks are already \(O(\varepsilon^r)\). Thus each singleton wedge vanishes to order \(2r\) after subtracting the first aligned column from the other two (the proportionality factors are units).

## 3. Nonzero alternating coefficient at the anchored low argument

Use the transpose maps \(G_B^{\mathsf T},G_C^{\mathsf T}\) on variables. Modulo \(\varepsilon\), their high quotient maps on the field are multiplication by \(\beta_B=x_B/x_A,\ \beta_C=x_C/x_A\): this follows by testing \(G_B M_A^{BC}=M_B^{AC}\) on the high-high field pairings and using nondegeneracy of \(\lambda(xy)\), and likewise cyclically. The low maps at residue are multiplication by these **same** scalars. To verify for \(B\), the exact relation \(g_A G_B=g_B\) maps the low vector whose \(j\)-coefficient is \(x_A\) to that having coefficient \(x_B\). Both corresponding core coefficient lines, once \(B\)'s is multiplied by \(\beta_B\), annihilate \(x_A\). By §1 all three residue levels in these two modes are matched by field multiplication. The kernel condition at the core fixes the multiplier's projective class (its possible ratio lies in \(K^\times\) since the annihilator field line is one-dimensional over \(K\)). Thus \(\beta_B b_s^0,\beta_B b_t^0\) are proportional over \(K\) to \(a_s^0,a_t^0\), respectively. The exact low-map relation on \(g_A\) determines the two singleton proportionality scalars in the congruence from §2. Since their two coefficient lines span \(F\), these tests force the low map to be precisely \(\beta_B\) times the identity. Repeat for \(C\), and use \(\beta_A=1\).

Evaluate the full alternating trilinear form on the two low arguments \(g_A,m\) and one high argument \(z\), with \(m\) chosen linearly independent of \(g_A\) in the low space. Every aligned term in \(J\) contributes zero exactly. The omitted term \(k\) contributes zero exactly because its three vectors all annihilate \(g_A\). The two singleton contributions are \(O(\varepsilon^{2r})\) and their weights are units. So the coefficient at order \(r\) **must vanish**.

Instead compute that coefficient from division trace. As in C1092 §3, the base low maps and induced high maps multiply by the same \(\beta_i\), and the underlying grade-one coefficient is the original trace on two \(Fj\) and one \(F\) variable. Here the exact anchor \(g_A\) maps to low \(g_B,g_C\) with no high spill, by the covector identities. Any high spill of \(m\) starts at order \(r\); for each role of that spill, swap the other two roles of \(g_A,z\). Their residue degree-two pairing is symmetric after scaling by the common field multipliers, so these two spill contributions cancel. High-to-low spills of \(z\) multiply the all-low block and cannot contribute at order \(r\). No all-high block is involved because the anchored argument stays low exactly. Initial complementary-coordinate choices may introduce field-valued spills of a low lift \(l j\); their contributions cancel in the full alternator by the same role swap as in C1092 (and one may choose the physical low section exactly \(Fj\) by taking its trace-annihilator as the transverse coefficient complement).

The surviving coefficient is exactly
\[
 \lambda\!\left(\beta_A\beta_B\beta_C\,z\,\bigl(x\partial y+y\partial x\bigr)\right),
\]
where \(x=x_A\ne0\) and \(y\in F\) is the low \(j\)-coefficient of \(m\). It is nonzero for some \(z\): choose \(y/x\notin K\), then \(x\partial y+y\partial x=x^2\partial(y/x)\ne0\), and the field pairing is nondegenerate. This contradicts the exact anchored alternator vanishing.
