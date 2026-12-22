# C1097. The four-cluster quadruple profile is impossible

For a hypothetical characteristic-two division quaternion seven-term formal approximation in the multiheaded regime of C1093, this excludes the remaining four-cluster profile \((4,1,1,1)\). Combined with C1092 and C1094–C1096, the common partition of any multiheaded seven-term arc must have **two or three clusters**. Monoheaded roles remain unclassified. The proof uses local lattice self-duality plus low-coordinate stability to avoid assuming regularity of the third divided differences.

## 1. Scalar determinant balances force every local Lagrange valuation

Let \(T\) be the four-index cluster. Use \(u_i=v_i+2r\). In role \(A\), put \(\delta_A(P)\) for the gap of any pair \(P\subset T\), and \(\rho_A\) for the valuation of its scaled four determinant. For a triple \(I\subset T\) write \(r+m_A(I)\) for the unscaled wedge-content valuation. First and primitive second divided differences, exactly as C1094 §3, give
\[
 m_A(I)=\sum_{P\subset I,\ |P|=2}\delta_A(P)+\ell_A(I).
\]
Here \(\ell_A(I)=\nu\) of the scaled second Newton difference; it is not assumed regular. The quadruple determinant after appending singleton \(s\) to \(I\) has valuation \(2r+m_A(I)+\eta_A(I,s)\). For fixed \(I,A\), \(\eta\ge0\), and among the three singleton levels at most one \(\eta\) is positive, by projection of the cubic from its tangent line (the first confluent difference is known from C1094).

Cut the three singleton indices. Every surviving term evaluation has valuation \(r\) (rainbow triple and quadruple). Hence \(\sum_{i\in T}u_i+\rho_B+\rho_C=0\), and cyclic comparison gives \(\rho_A=\rho_B=\rho_C=\rho\), \(\sum_Tu=-2\rho\).

**Cut one cluster index \(k\) and two singleton indices.** The complement is \(I=T\setminus k\) plus the remaining singleton \(s\). The determinant balance with cut role \(A\) is
\[
  \sum_{i\in I}u_i+u_s+\sum_{j\in I}\delta_A(kj)
       +m_B(I)+m_C(I)+\eta_B(I,s)+\eta_C(I,s)=0. \tag{1}
\]
Varying \(s\) and comparing cyclic versions shows \(\eta_A(I,s)-\eta_B(I,s)\) independent of \(s\). As there are three singleton levels, at least one has both \(\eta\)'s zero. Therefore \(\eta_A=\eta_B=\eta_C\) for each \(I\), and \(u_s+2\eta(I,s)\) is constant over singleton \(s\). With at most one positive \(\eta\), the common value is \(\max_s u_s=:U\). This forces \(\eta(I,s)=\eta_s\) independent of \(I\) and \(u_s=U-2\eta_s\) for each singleton.

**Cut two cluster indices \(P\) and singleton \(s\).** With \(Q=T\setminus P=\{j,k\}\), the two live cluster evaluations have valuation \(r+m_A(P+j)+\eta_A(P+j,s)-\delta_A(P)\), and its \(k\) analogue; the two live singleton evaluations have valuation \(r\). The other two roles contribute repeated pair penalties \(\delta_B(Q)+\delta_C(Q)\). Varying \(s\), the variable portion of the equation is \(\sum_{s'\ne s}u_{s'}+2\eta_s\), which equals \(2U-2\sum_{s'}\eta_{s'}+4\eta_s\). Therefore all \(\eta_s=0\), and all singleton \(u_s=U\).

**Cut the cluster triple \(I=T\setminus k\).** The four live sites form a rainbow set. The singleton evaluations have valuation \(r\) (all \(\eta=0\)); the single live cluster evaluation has valuation \(r+\rho-m_A(I)\). Thus \(m_A(I)=u_k+3U+\rho\), common across roles. Return to the cut of pair \(P\) plus singleton. Role comparison shows \(-2\delta_A(P)+\delta_B(Q)+\delta_C(Q)\) independent of cyclic permutation. Subtract two such equalities, then repeat with \(P,Q\) exchanged: \(2(\delta_A(P)-\delta_B(P))+(\delta_A(Q)-\delta_B(Q))=0\) and its swapped equation. Integer valuations have no 3-torsion, so the pair gaps all agree across roles. Write \(\delta(P)\), \(S=\sum_{P\subset T,\,|P|=2}\delta(P)\), and \(D_k=\sum_{j\ne k}\delta(kj)\).

Substituting \(m(I)=u_k+3U+\rho\) and \(\sum_T u=-2\rho\) into (1) gives \(u_k=-D_k-7U\). Hence \(\rho=S+14U\). In the pair \(P\) plus singleton cut the remaining equation after division by 2 is
\[
  u_j+u_k+4U+\rho-\delta(P)+\delta(Q)=0.
\]
The graph identity \(D_j+D_k=S-\delta(P)+\delta(Q)\) gives \(4U=0\), hence \(U=0\). We have proved
\[
  u_s=0,\qquad u_k=-D_k,\qquad \rho=S,\qquad m(I)=\sum_{P\subset I,\ |P|=2}\delta(P).
\]
In particular the scaled \(\mu_i=\varepsilon^{2r}w_i\) have exactly Lagrange-pole valuations on the quadruple, and unit values on singletons.

## 2. A self-dual lattice becomes the common evaluation order

Do not infer regularity of the scaled third divided difference from \(\rho=S\): it could have a pole parallel to a second difference. Instead let \(L_A\subset O^4\) be the \(O\)-span of the four scaled coefficient rows restricted to the quadruple. Its determinant index valuation equals \(\rho=S\), and it contains \(1,t_A\). Repeat for \(B,C\). The diagonal pairing of weight \(\mu\) on the quadruple is integral between \(L_A,L_B\): contract the scaled tensor with the low row \(1\) in the other mode, and subtract the three regular singleton contributions. The whole contraction contains at most two high variables and is regular. Determinant valuation \(S+S+\sum_{k\in T}u_k=0\) gives perfectness. All three pairings are perfect, so all three lattices are one self-dual \(L\) by the same dual-lattice argument as C1095.

Now contract with the low row \(t_A\) instead of \(1\) in role \(A\). The same regularity gives \(\lambda(t_A L L)\subset O\), where \(\lambda(f)=\sum_{i\in T}\mu_i f_i\). Self-duality implies \(t_A L\subset L\). Since \(1\in L\), the whole evaluation algebra \(R_A=O[t_A]\subset O^4\) is contained in \(L\). Its explicit Newton/Vandermonde basis has index valuation \(S\); containment plus equal index gives \(L=R_A\). Analogously it is the evaluation order of all three modes. Thus the recoverable regularity of the third Newton difference is a *consequence* of the tensor's mixed-block integrality, not just of the determinant.

Adjoin singleton factors as before. The common rank-seven order has a perfect integral \(\lambda\)-pairing, and the scaled frames have independent four columns on the four distinct residue levels. C1095's order-based low alignment applies, and C1092's order-\(r\) alternator contradiction completes the exclusion.
