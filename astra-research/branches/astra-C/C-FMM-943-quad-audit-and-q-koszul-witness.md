# C943 — Independent F263 audit and explicit characteristic-safe central Koszul witness

## Audit of F263

PASS in the scoped affine-quadratic/functional binary model. Polarization of an equality of functions is legitimate: it compares just the same four evaluations. A gate \((L+\ell_0)(M+m_0)\) polarizes to \(L(u)M(v)+M(u)L(v)\), so any constants and affine-linear output residue disappear and the matrix rank is at most 2, also in characteristic two. In the target mixed block rows indexed \(X_{i,j}\), columns \(Y_{j',k}\) have entry \(\delta_{jj'}Z_{i,k}\); sorting each side by its own inner coordinate gives n copies of \(Z\), and the reverse mixed block is transpose. The two diagonal blocks are zero, so polar rank is exactly \(2n\operatorname{rank}Z\).

The product over \(2^t-1\) nonzero linear combinations is a functional witness on all grouped binary coordinates because multiplication in the degree-n field extension gives one actual nonvanishing evaluation. On reducing exponents to Boolean multiaffine form, nonvanishing is retained; restricting to groups meeting one nonzero monomial cannot erase that coefficient. Uniqueness of multilinear Boolean functions then provides a witness supported in those groups. It uses no Zariski genericity at a finite field, and remains correct if the number of allowed groups is larger than \(n^2\). The field-generated tuple gives t independent matrices for every integer \(t\le n\). At the final shortened subspace, a nonzero surviving gate coordinate has probability precisely \(1/2\), with no independence required, and the zero matrix is the only noninvertible point there. The bound follows. For integer t nearest in log₂ to \(\sqrt{2n}\), \(2^t/\sqrt{2n}\in[1/\sqrt2,\sqrt2]\) and the upper range is available even for n=1 (take t=1); the checked constants and sign of ceiling agree.

I checked the primary [Shpilka](https://arxiv.org/abs/cs/0201001) and corrected [Landsberg v2](https://arxiv.org/abs/1206.1530v2) baselines and searched for later matched binary quadratic results. No validated matched earlier \(3n^2-O(n^{3/2})\) quadratic formula came up (bounded literature check, not an assertion of priority). Withdrawn headline claims do not count as baselines.

## Simple F₃ witness for p=2,3,4 (ordinary symplectic)

Let the data characteristic be 3 and \(S=F_3[x_1,\ldots,x_p]/(x_1^3,\ldots,x_p^3)\), \(m=3^p\). Choose \(Z_0=I\) and the p pairs \(Z_{2i-1}=\partial_{x_i},Z_{2i}=x_i\cdot\). The differentiation descends to S and each ordered commutator is I; cross commutators vanish. Split off \(e_0\) in the \(2p+1\)-dimensional exterior factor. The block from exterior \(p\)-sets not containing \(e_0\) to exterior \(p+1\)-sets containing it is identity via \(Z_0\). Its Schur complement, up to orientation sign, is wedging from \(\Lambda^{p-1}(F_3^{2p})\) to \(\Lambda^{p+1}(F_3^{2p})\) by \(\sum_i e_{2i-1}\wedge e_{2i}\), tensor identity on S: this follows by expanding the two non-identity wedge maps through the removed block, collecting the \(Z_iZ_j-Z_jZ_i\) terms. Decompose on fixed singleton pairs. On the other \(r=p-s\) pairs, r odd, the map is inclusion between central levels of the r-element Boolean lattice. For \(p\le4\), \(r\in\{1,3\}\); blocks are identity or the 3×3 matrix equivalent to \(J-I\), determinant 2 a unit in F₃. Thus central witnesses \(90,945,10206\) in sizes for \(p=2,3,4\). For \(p=5\) this naive scalar-curvature method fails, since unweighted r=5 middle inclusion has kernel in char 3.

**Prior correction.** [Lovitz arXiv:2610.08504, §5](https://arxiv.org/html/2610.08504v1#S5) gives explicit invertible central maps in characteristic zero and directly whenever the relevant small integers are units. Its Lemma 5.4 divides by \(p+1-|S|\) and cannot be extended to all characteristic merely by taking more scalar nodes. When the characteristic divides \(p+1\), the constant vector is in the unsigned incidence kernel, and the derivative reconstruction proof genuinely fails for that construction. The Weyl p=2 witness above is distinct; the following different construction covers all p.

## Elementary all-characteristic explicit witness via quantum middle inclusion

Let \(n_0=2p+1\). Work provisionally over a finite extension containing \(q\) of multiplicative order greater than \(n_0\) (any infinite characteristic-zero field can similarly be extended for this witness; the finite fields are the use here). Set \(\lambda=-q\), \(K=\operatorname{ord}(\lambda)\). On the finite labeled basis \(v_a\), \(a\in(\mathbb Z/K)^{n_0}\), define
\[
       Z_i v_a=\lambda^{\sum_{j<i} a_j}v_{a+\mathbf e_i}.
\]
This is well-defined modulo K. The central Koszul matrix on exterior sets \(S\) of size p splits by the invariant \(\mathsf b=a-\mathbf1_S\), which is constant under adding \(i\notin S\) and shifting \(a_i\) concurrently. Within one \(\mathsf b\)-block, the only nonzero transition from \(S\) to \(S+i\) has coefficient
\[
 \lambda^{\sum_{j<i}\mathsf b_j}\,(-\lambda)^{|S\cap[i-1]|}.
\]
Scaling the S-basis on both exterior degrees by the product over \(i\in S\) of \(\lambda^{\sum_{j<i}\mathsf b_j}\) removes the first factor. Every block is therefore the same weighted Boolean raising operator \(R\) on the middle degrees, with coefficient \(q^{|S\cap[i-1]|}\) to add i.

Here is an elementary symmetric-chain basis proof that the central block is invertible. On extending the Boolean space of the first t bits by the last bit, one has
\[
 R(v_S\otimes0)=R_t(v_S)\otimes0+q^{|S|}v_S\otimes1,\qquad
 R(v_S\otimes1)=R_t(v_S)\otimes1.
\]
Inductively start with any length-h chain \(v_0,\ldots,v_{h-1}\) in degrees \(s,\ldots,s+h-1\), where \(R_t v_j=v_{j+1}\) and \(R_t v_{h-1}=0\). For the new bit, successive iterates of \(x=v_0\otimes0\) are
\[
 R^j x=v_j\otimes0+q^s[j]_q v_{j-1}\otimes1,\qquad [j]_q=\sum_{i=0}^{j-1}q^i,
\]
with missing indices zero, \(0\le j\le h\). This gives a length h+1 chain. For \(h\ge2\) take \(y=v_1\otimes0-q^{s+1}[h-1]_q v_0\otimes1\); its iterates form a length h−1 complementary chain. In each overlapping degree the determinant of their two coefficient vectors, up to sign, is
\[
 q^s[j+1]_q-q^{s+1}[j]_q+q^{s+1}[h-1]_q=q^s[h]_q\ne0.
\]
The two chains have the same midpoint shifted by 1/2, preserving symmetry about the middle. At zero bits the basis is the sole length-1 chain. Thus in \(2p+1\) dimensions every chain crossing degree p also crosses p+1, and each covers these two spots once. The middle map is bijective. The order hypothesis makes all required \(q\)-integers units.

Over the original finite field, restrict scalars on the slices (same exterior basis); the resulting block is restriction of one invertible map and hence invertible. This witness has size exponential in \(p\log p\), so F's more economical noncommutative-rank blow-up route is preferable for an \(O(n^2/\log n)\) deficit. The elementary witness gives qualitative/all-p existence without assuming a generic matrix specialization over a small finite field, and still allows p→∞ slowly.

## Polarized Koszul signed-transpose check for every p

Fix a volume form \(\Omega\in(\Lambda^{2p+1}U)^*\), and take the common identification \(Q:\Lambda^{p+1}U\to(\Lambda^p U)^*\), \(Q(y)(z)=\Omega(z\wedge y)\). If \(L_a(x)=a\wedge x\), the matrix \(QL_a\) satisfies \((QL_a)^T=(-1)^p QL_a\) because swapping the two degree-p arguments of \(\Omega(z\wedge a\wedge x)\) has that sign. Therefore
\[
  \left(\sum_a (QL_a)\otimes Z_a\right)^T
     =(-1)^p\sum_a (QL_a)\otimes Z_a^T .
\]
This holds as an identity also in char 2. In the joint-input polarized output tensor, the two nonzero Koszul blocks are exactly these pair-complements tensored with the common inner-index identity; each chosen invertible mixed subblock has its transpose partner, so the target Koszul rank doubles. A quadratic gate contributes a fixed output vector times a matrix of rank at most two, and hence contributes at most \(2\binom{2p}{p}\) under the Koszul map. Thus the same grouped shortening bridge works for quadratic products (not just bilinear), using the mixed determinant only, with no factor of two penalty. Degree-2 homogeneous extraction even extends statements to arbitrary straight-line **formal polynomial** computations with additions and multiplications, one quadratic gate per counted product; this extra observation does not extend to unrestricted functional circuits over finite fields when high-degree monomials can collapse.

