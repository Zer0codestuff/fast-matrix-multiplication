# C1057. Any exact saturated *multilevel* triangular tensor has a constrained commutator flag

This is a candidate extending the C1054 auxiliary geometry, not its final exclusion. Let \(M_X=X\otimes I_t+\Delta_X\) with arbitrary strictly upper triangular width-block error in any fixed complete ordering of t scalar widths; each diagonal width block is exactly X. This includes many-level rather than one square-zero cross. Assume ordinary rank \(3t\) over an algebraically closed field. Normalize \(M_I=I\) and \(D_I=I\) as before (the inverse triangular output shear preserves the class) and use the exact square auxiliary commutator factorization on \(G=\mathrm{Gr}(2,\mathrm{Mat}_2/KI)=P^2\):
\[
 V_{\rm phys}\otimes O \xrightarrow{\mathcal P} K\otimes\mathcal S^*
                 \xrightarrow{\mathcal Q} V_{\rm phys}\otimes O(1),
 \quad \mathcal Q\mathcal P=\pm[M_X,M_Y].
\]
The two maps are square of rank \(2t\), and the native triangular diagonal of the composition takes the same \(2\times2\) physical commutator \(C(X,Y)\) in every width. It is invertible off the reduced conic q; its determinant is \(\pm q^t\). No assumed ordinary rank semicontinuity under contractions.

Let \(V_i\) be the invariant first i width levels (\(\dim 2i\)) and \(F_i\) the saturation of \(\mathcal P(V_i\otimes O)\) in the middle locally free sheaf. Equivalently \(F_i=\ker(\mathcal Q\bmod V_i)\), since the former and latter have the same generic image, the latter is saturated and the quotient embeds into a bundle. In particular every \(F_i\) is reflexive (and locally free on the smooth surface). Set \(G_i=F_i/F_{i-1}\), torsion-free rank two. On width i the factorization induces global generically-invertible maps
\[
 O^2 \xrightarrow{P_i} G_i \xrightarrow{Q_i} O(1)^2,\qquad
             Q_i P_i=\pm C(X,Y),
\]
where the actual diagonal composition is guaranteed by triangularity. The cokernels in codimension one can occur only on q. At its DVR the determinant of the physical 2×2 commutator has valuation exactly one, so the two Smith determinant valuations of \(P_i,Q_i\) are respectively \(e_i,1-e_i\) with \(e_i\in\{0,1\}\).

### The two kinds of width-layer and the point ledger

- If \(e_i=0\), \(P_i\) in codimension one is an isomorphism; its map into \(G_i^{**}\) is then an isomorphism globally by reflexive equality. Since \(P_i\) actually lands in \(G_i\subset G_i^{**}\), this forces \(G_i=O^2\), with no punctual defect.
- If \(e_i=1\), \(Q_i\) is an isomorphism in codimension one, giving \(G_i^{**}=O(1)^2\). Its quotient \(Z_i=O(1)^2/G_i\) is finite length. It is annihilated by the reduced conic equation since \(Q_i P_i\) is the actual physical commutator, whose adjugate gives that equation times identity on the target. Thus these are actual sheaves on the smooth conic, not just set-theoretic support.

The total first Chern class of the middle is \(tH\), so there are \(t/2\) bits of each type (hence t even). Its \(\mathrm{ch}_2=-t/2\), using \([\mathcal S^*]=3[O]-[O(-1)]\). The layers with e=1 contribute \(1-\operatorname{length}(Z_i)\) and the others 0, giving the **exact length budget**
\[
        \sum_{i:e_i=1}\operatorname{length}(Z_i)=t .
\]
Moreover every prefix has at least as many zeros as ones. Indeed \(\mathcal S^*\) is stable of slope \(1/2\): any destabilizing saturated line would have degree ≥1 and give \(H^0(\mathcal S^*(-d))\ne0\) for d≥1, impossible by \(0\to O(-1)\to O^3\to\mathcal S^*\to0\) and vanishing of H¹ of line bundles on \(P^2\). A direct sum is semistable; \(F_i\) of rank \(2i\), first Chern degree \(2\sum_{j\le i}e_j\), has slope at most \(1/2\). This exact argument treats the reflexive hull of each quotient rather than silently making it a vector bundle at all finite points. The resulting Dyck constraint applies to every width flag preserving the actual triangular tensor, not just one coordinate ordering.

### Open point

For a single rectangular cross, C1053–54 match one pure opposite block's finite cokernel of length t to disjoint rank-one short-index supports via simple Smith tangent behavior. Here the length is split among numerous successive \(Z_i\) on the same conic. \(F_i\) is only the saturated *sheaf* kernel of the quotient map; its fiber need not equal the fiberwise kernel at the finite failure points. Thus attributing each successive \(Z_i\) to short-term supports would require a local filtered lift/weight argument, not an iteration of the earlier independent-block proof. A true analysis of those defects could extend the exact exclusion beyond the threshold's single cross; the displayed combinatorial and length constraints alone do not.
