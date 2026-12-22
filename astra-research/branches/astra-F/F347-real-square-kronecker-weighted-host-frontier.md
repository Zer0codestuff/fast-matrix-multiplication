# F347 — Exact real conditioning frontier for square mixed pencils with uniform nonreal primary lengths

Let T be a concise real square \(D\times D\) two-slice tensor, in Kronecker form with b positive-length right blocks and b positive-length left blocks. Its regular block has semisimple real eigenvalues. At each nonreal eigenvalue \(\lambda\), all Jordan blocks for that \(\lambda\) have a common length \(L_\lambda\); different conjugate pairs may have different lengths. Write \(m_\lambda\) for the number of those blocks at \(\lambda\) (do not double for its conjugate), and \(m=\max m_\lambda\) or zero if none. Bias uses the tensor Frobenius norm; \(\Gamma\) is the largest product of three Euclidean factor norms.

There is a positive bias floor at \(r<D\), and also at \(r=D\) when \(b=0<m\). At \(r=D+s\) where \(s\ge b+m\), there is an exact bounded tape. In every remaining case the exact exponent in
\[
  \inf_{\operatorname{bias}\le\varepsilon,\ \operatorname{count}\le D+s}\Gamma
           =\Theta(\varepsilon^{-g})
\]
is the **smallest integer \(g\ge1\)** satisfying
\[
        m\ \le\ b(g-1)+s(g+1).
\]
Native-real actual isolated-RNE error is then \(\Theta(u^{1/(1+g)})\) by F327; the result assumes exact linear maps and continuum/high-precision inputs, not fully rounded SLPs. Different fixed bases do not affect exponents. In particular with one singular pair and m copies of a real 0/1 3-cycle, at the same minimum border count D the complex accuracy is \(u^{1/2}\) (F345) and the real accuracy is \(u^{1/(m+2)}\). At cap \(D+s\) the corresponding real exponent changes at the explicit threshold above, not at every increment. This is a fixed-dimensional literal matrix-product restriction, not a dense-MM exponent improvement.

The common-length hypothesis is only within each nonreal primary, and only needed for the sharp lower. The same matching construction gives an upper for unequal chains; the lower then counts the total cluster dimension divided by its *maximum* length rather than its number of Jordan blocks, so does not claim matching there. Regular real defective blocks and rectangular real shape are outside this full theorem.

## 1. Stable square extension of any approximate tape, with O(1) ancillary couplings

Fix any tape of length \(\le r=D+s\) and bias \(O(\varepsilon)\), padding by zero terms as needed (give a zero term any real unit first form). Normalize each scalar left form \(\ell_i\) to Euclidean norm one. Redistribute the other two norms so \(\|u_i\|,\|v_i\|\le\sqrt{\Gamma}\). Since the target is nonzero and the count fixed, near-target \(\Gamma\) also has a uniform positive lower bound. Let U have output columns and V have input rows, so \(M'(z)=U\operatorname{diag}(\ell_i(z,-1))V\) in the \(x=z,y=-1\) chart. The horizontal and vertical slice flattenings have full physical rank D at small bias; the same reasoning as F345 yields last singular values at least \(c/\sqrt{\Gamma}\) for U (full row rank) and V (full column rank).

Let Z have orthonormal columns spanning \(\ker U\) and Y have orthonormal columns spanning \(({\rm im}\,V)^\perp\). Complete U underneath by \(\Gamma^{-1/2}Z^*\) and V to the right by \(\Gamma^{-1/2}Y\); both completions are real, and their inverses have norm \(O(\sqrt{\Gamma})\) by orthogonality. The square extended evaluation matrix \(\widehat M(z)\) is their product with the same diagonal profiles. On any fixed closed disk off the real axis all those profiles have moduli bounded below on normalized real \(\ell_i\); hence \(\widehat M(z)\) has analytic inverse with norm \(O(\Gamma)\) there. The physical leading \(D\times D\) block remains \(M'\). Each cross block between new coordinates and any old physical group has norm \(O(1)\) on that disk: one side is a completion of norm \(\Gamma^{-1/2}\), the other is bounded by \(O(\sqrt{\Gamma})\). The new-new block is \(O(\Gamma^{-1})\).

## 2. Analytically reduce to one nonreal cluster and b+s channels

Fix \(\lambda\), and a small disk centered there not meeting the real axis or any other regular eigenvalue. Use fixed Kronecker/Jordan coordinates, allowed complex just for this proof, and a fixed regular-singular pivot: all regular blocks except the \(\lambda\)-cluster, plus a full-normal-rank square minor of the singular part. The latter can be chosen from the y shift of each \(L_j\) or its transpose, invertible on the chosen chart. At the exact target the normal singular pivot has size \(D_{\mathrm{sing}}-b\) and its singular Schur complement is identically zero. The full pivot stays uniformly analytically invertible on the disk under small bias. Eliminate it by Schur; the remaining block has the \(n_\lambda=m_\lambda L_\lambda\) physical cluster coordinates, b physical defect coordinates, and s artificial coordinates. Its inverse is a subblock of the extended matrix inverse (up to fixed rearrangement), so analytic with norm \(O(\Gamma)\). In shifted variable \(w=z-\lambda\) the block is
\[
       \begin{pmatrix} R(w)&F(w)\\ E(w)&D(w)\end{pmatrix},
       \qquad R(w)=wI-N+O(\varepsilon)
\]
where \(N\) is the fixed nilpotent cluster. Entries analytic; the cross F columns and E rows of the b physical modes are \(O(\varepsilon)\), because there was target block separation; those of the s ancillary modes are \(O(1)\) by §1. Schur elimination preserves the two scales: cluster-to-pivot coupling is only \(O(\varepsilon)\), and a pivot-to-ancillary coupling is at worst \(O(1)\).

The block R need not itself be a linear pencil after elimination. Use a fixed similarity on the nilpotent cluster to make \(\|N\|\) much smaller than the disk radius; the norm loss is fixed. Write \(R(w)=wI-N+\sum_{j\ge0}\Delta_j w^j\), with Cauchy bounds \(\|\Delta_j\|\le C\varepsilon R_0^{-j}\) for a fixed disk radius \(R_0\). Solve \(K=N-\sum_{j\ge0}\Delta_j K^j\) by contraction on a fixed sufficiently small norm ball about N: all powers converge absolutely, and the difference of the right-hand sides is \(O(\varepsilon)\) times the difference of the two matrices by telescoping powers. In particular \(K=N+O(\varepsilon)\). The exact telescoping identity gives
\[
 R(w)=L(w)(wI-K),\qquad
 L(w)=I+\sum_{j\ge1}\Delta_j\sum_{a=0}^{j-1} w^{j-1-a}K^a .
\]
This factorization is on the indicated side because coefficients multiply on the left. On a smaller fixed disk \(L=I+O(\varepsilon)\) is invertible. Left-rescale the cluster by \(L^{-1}\) and put \(Q=wI-K\). This keeps the two channel scales and bounded analytic inverse. Choose a fixed intermediate contour with \(|w|>\|K\|\).

Now remove both cross Taylor tails. If \(F(w)=\sum F_j w^j\), \(E(w)=\sum E_j w^j\), put \(F_*=\sum K^j F_j\), \(E_*=\sum E_j K^j\), matrices independent of w. Analytic division (the same telescoping) gives \(F=F_*+Q H_F\), \(E=E_*+H_E Q\). Use right shear with upper-right block \(-H_F\) and left shear with lower-left block \(-H_E\), diagonal identity in both. The new cross blocks are *exactly* \(F_*,E_*\). Shears and inverses are uniformly bounded on the smaller disk by Cauchy estimates. Hence the final reduced inverse G is analytic with norm \(O(\Gamma)\), and its underlying constant cross blocks retain O(\(\varepsilon\)) physical / O(1) auxiliary scales. The resulting lower-right block need not have special structure. This removal permits two independent channel prices even when arbitrary auxiliary directions couple strongly to physical defects.

## 3. Two-sided moment constraints, with different prices for the two channel types

On the contour,
\[
       Q^{-1}=G_{RR}-Q^{-1}F_*G_{BB}E_* Q^{-1}.
\]
It follows from block inverse, or from the two equations \(G_{RR}Q+G_{RB}E_*=I\), \(QG_{RB}+F_*G_{BB}=0\). The analytic term integrates to zero, and \(\frac1{2\pi i}\oint Q^{-1}\,dw=I\).

Let \(p,q\) be nonnegative integers. Prescribe a unit row \(u^*\) whose moments \(u^*K^j F_*\) vanish for \(0\le j<L_\lambda(p-1)_+\) on the b physical channels and for \(0\le j<L_\lambda p\) on the s artificial channels. This costs at most \(L_\lambda[b(p-1)_++sp]\) dimensions. For a unit column \(v\), impose analogously \(E_* K^j v=0\) for lengths \(L_\lambda(q-1)_+\) and \(L_\lambda q\), costing \(L_\lambda[b(q-1)_++sq]\). If the two total costs are strictly below \(n_\lambda=m_\lambda L_\lambda\), their nullspaces intersect after Hermitian identification, so choose \(u=v\) with \(u^*v=1\). There is no small-angle division.

On the contour, expand the resolvent by finitely many powers. Since \(K^{L_\lambda}=O(\varepsilon)\) (fixed \(N^{L_\lambda}=0\)), the vanishings give \(\|u^*Q^{-1}F_*\|=O(\varepsilon^p)\) and \(\|E_*Q^{-1}v\|=O(\varepsilon^q)\). In either estimate physical modes bring one free \(\varepsilon\) from the respective cross block; artificial modes bring none. The exact tail identity is \(Q^{-1}=\sum_{j=0}^{H-1}w^{-j-1}K^j+w^{-H}Q^{-1}K^H\), with H set per channel type. Thus the contour identity forces \(1\lesssim\Gamma\varepsilon^{p+q}\).

For \(h=p+q\ge2\), take \(p,q\ge1\). The condition is \(m_\lambda>b(h-2)+s h\), giving lower \(\Gamma=\Omega(\varepsilon^{-h})\). Taking \(\lambda\) attaining m and \(h=g\), this is exactly the strict failure of the upper capacity at \(g-1\), whenever \(g\ge2\). For \(g=1\), if \(s<b\) use F344. If \(b\le s<b+m\), F345's single protected nonreal evaluation gives the same lower at \(A+(s-b)\), because \(m>s-b\). For \(b=0,r=D,m>0\), the real-spectrum argument gives a positive floor (F341). If the cluster chain lengths differ, use the actual total dimension and the maximum length in the moment counts; this weaker lower is still valid, but not generally sharp.

## 4. Matching weighted capacity by exact pole assignment and joins

Pair all b physical right/left blocks. At integer exponent \(g\ge1\), allocate the nonreal conjugate Jordan pairs independently per eigenvalue pair into b bridge groups holding at most \(g-1\) copies each, and s standalone groups holding at most \(g+1\) each. Different conjugate pairs coexist without consuming one another's quota. The capacity inequality guarantees the distribution; the semisimple real eigencoordinates are already exact.

Within a group join consecutive chains for each \(\lambda\) by replacing superdiagonal gaps by \(t\), and join the conjugate chains identically as in F341. This perturbs the regular pencil by \(O(t)\). For a group with largest copy count h, diagonal grading by powers from 0 to \(h-1\) across the original chains gives similarity \(K_t=S_t K_* S_t^{-1}\) to a **fixed real cyclic** matrix. Its \(\|S_t\|\le1\), \(\|S_t^{-1}\|\le t^{-(h-1)}\) in fixed canonical coordinates. Distinct irreducible roots within the group give coprime cyclic summands, hence real cyclicity even if chain lengths differ.

A standalone nonempty group uses one fixed real rank-one companion feedback (F341), conjugated by \(S_t\), at the price of one extra product and amplitude \(O(t^{-(h-1)})\le O(t^{-g})\). For a nonempty bridge group use the fixed F346 double-bridge prescription with \(K_*\) as regular part, then scale physical output groups as \(I,t S_t,t^{h+1} I\) and input groups as \(I,t^{-1}S_t^{-1},t^{-(h+1)}I\). Both adjacent bridges are \(O(t)\) (on the second, \(t^h\|S_t^{-1}\|\le t\)); the direct crossing is \(O(t^{h+1})\), and the actual regular block is \(K_t\). The amplitude at the physical dimension count is \(O(t^{-(h+1)})\le O(t^{-g})\). Empty bridge groups use the \(O(t^{-1})\) F344 pair. All counts sum to at most \(D+s\); take \(t=O(\varepsilon)\). If \(s\ge b+m\), compute all singular blocks exact (b spare) and use m real cyclic rank-one repairs without small joins, giving the bounded phase. This exact-rank threshold itself is classical.

## Verification and novelty limits

Replay `python3 f347-replay/verify_weighted_real_capacity.py` checks exact rational group counts and ordered products under the asymmetric physical bridge grading, and rational core identities of the analytic division (the contraction, contour and compactness arguments are analytic). Primary prior on exact ranks: [JáJá](https://epubs.siam.org/doi/10.1137/0208037), [Sumi–Miyazaki–Sakata](https://arxiv.org/pdf/0808.1167). F341 and F346 are special-case predecessors, but do not imply this new all-budget weighted-host law; the two-sided analytic constant-coupling reduction is essential. No global novel exact rank or dense-MM exponent claim. No publication.
