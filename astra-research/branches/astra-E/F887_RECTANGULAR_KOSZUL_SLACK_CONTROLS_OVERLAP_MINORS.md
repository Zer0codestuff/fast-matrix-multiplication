# F887. The native Chow pole converts Koszul slack into bounds on long-overlap minors

Private generalization of F875 beyond literal saturation. Let \(q=a+b-1\), \(p=a-1\), \(\delta=\binom{q-1}{p}\), and consider a length \(qt+h\) Laurent decomposition tending to full \(M_{a,b,t}\) with error order \(m>0\). Use primitive factors and separate scalar weights \(s_i\), with poles \(P_i=-\nu(s_i)\). Then:

1. At most h scalars have \(P_i<0\) (positive order).
2. Form the label matrix \(D_{\nu,u}=(\nu(B_i C_j u))_{i,j}\) for any physical \(u\in U,\nu\in V^*\), with coefficients in the parameter DVR. On the common subset of labels with \(P_i\ge0\), **every minor of size \(\delta h+1\) vanishes modulo \(\epsilon^m\)**. One can also use any off-diagonal submatrix on disjoint row and column label sets, without pole restrictions on those labels. The assertion is polynomial in \(u,\nu\), so they may themselves move integrally.
3. For an exact ordinary decomposition, this gives the general \(R(M_{a,b,t})\ge qt+\lceil t/\delta\rceil\), because the matrix \(D_{\nu,u}\) then has rank t for all nonzero \(\nu,u\) by concision. In \(2,2,t\) this reproves the known exact value \(\lceil 7t/2\rceil\) (Shitov with GPT-5.6 Sol, see comparator below); no new ordinary rank claim there. The variational minors give actual restrictions on near-saturation border arcs, not a general border lower above qt.

For \(h=0\) the off-diagonal/full overlap part recovers F875; the sharper denominator \(P_i\ge m\) there used additionally the nonzero diagonal scalar identity.

## 1. Complementary projector in the expanded term space

On a fixed good projected quotient \(\pi:A\to E\) as in F875, each \(W_i=\pi A_i\wedge-\) has rank \(\delta\) and can be factored as \(j_i p_i\) through its rank-\(\delta\) middle space using split integral maps (nonzero residue wedge). Let \(D_s\) be the block-diagonal scalar matrix of size \(\delta(qt+h)\). With the same \(\mathcal U,\mathcal V\) notation the actual \(K=\mathcal U D_s\mathcal V\) is invertible of size \(qt\delta\). Consequently
\[
 P=\mathcal V K^{-1}\mathcal U D_s
\]
is an idempotent of rank \(qt\delta\), and \(\mathcal V K^{-1}\mathcal U-D_s^{-1}\) has rank exactly \(\delta h\) over the fraction field. If k scalar weights vanish integrally (positive order), restrict this latter matrix to their principal block and multiply its columns by the corresponding scalar diagonal. The resulting block has residue \(-I_{\delta k}\), since \(\mathcal V K^{-1}\mathcal U\) was integral. Therefore \(\delta k\le\delta h\). This only uses a safe quotient at which all residual \(W_i\) have full term capacity.

Compose this rank-\(\delta h\) matrix with the block-diagonal exterior inclusions and projections \(j_i,p_j\). Its blocks become
\[
 L_{ij}=W_i(B_i K^{-1} C_j)W_j-\mathbf1_{i=j}s_i^{-1}W_i .
\]
On \(P_i\ge0\) principal labels (or arbitrary disjoint sets) it is integral, with every size-\(\delta h+1\) minor zero. Replace \(K^{-1}\) modulo \(\epsilon^m\) by \(K_M^{-1}\), valid on the dense safe quotient open. Thus the same minors vanish modulo \(\epsilon^m\) as rational functions of \(\pi\): after clearing denominators each coefficient vanishes on the dense ground-field open.

## 2. Simultaneous one-coordinate recovery per label from the Chow pole

For a generic rank-one short point \(x=u\otimes\nu\), choose a Chow-smooth quotient kernel through x as in F875 §2, avoiding both outer-wedge annihilation conditions for ALL finitely many residual heads. If \(z=0\) is the local Chow divisor, multiply the native-replaced L by z, then take its value on the divisor. Because all relevant minors of L vanish mod \(\epsilon^m\), those of this regularized residue matrix do as well. The diagonal scalar term is intrinsically regular and does not contribute. The inverse's native width-one simple-pole residue has the single exterior null vector and null covector of F875, with width factor \(I_t\). Thus the (i,j) residue block is
\[
 (\nu B_i C_j u)\, c\, \big(W_i\omega\big)\otimes\big(\psi W_j\big)
\]
for a common nonzero residue normalization \(c\). Each \(W_i\omega\) and \(\psi W_j\) is primitive with some unit coordinate by the chosen open. Keeping one such output coordinate per label i and one input coordinate per j extracts exactly \(D_{\nu,u}\) up to invertible row and column scalars. This proves its minor vanishing on a dense set of \(x\), hence polynomially for every \(u,\nu\) (expand the divisibility coefficientwise over the ground field). It also explains why the result remains about *minors modulo the whole error order*, not just an inequality between the leading ranks.

## 3. Exact consequence and prior comparator

For an exact decomposition all nonzero scalar weights are units. By concision of the tensor, its long factors on each side span the full respective long space. Hence for any fixed nonzero \(\nu\), the \(\nu B_i\) span \(W^*\); similarly the \(C_j u\) span W for any fixed nonzero u. Their pairing matrix has rank t, so \(t\le\delta h\). One may work over an algebraic closure without invalidating the resulting arbitrary-field lower (any exact decomposition over the original field extends). Strassen pairing of widths and one width-one classical block gives the matching integer upper in the 22 case.

The 22 exact theorem is already proved by Yaroslav Shitov, *Determining the tensor rank of (2,2,m) matrix multiplication with GPT-5.6 Sol* (Theorem 2, arbitrary fields, existing paper). This is an independent exterior-residue proof of that known value, not a new record. The genuinely distinct development is the \(\epsilon^m\) overlap-minor constraint with positive slack h and arbitrary short rectangle, which has not been compared for priority beyond the F701/F875 and standard projected Koszul machinery. In \((2,3,t)\) the ordinary corollary by itself is weaker than Yang 2609.14393. In the exact saturation case F875's double-pole conclusion remains stronger than this specialization.
