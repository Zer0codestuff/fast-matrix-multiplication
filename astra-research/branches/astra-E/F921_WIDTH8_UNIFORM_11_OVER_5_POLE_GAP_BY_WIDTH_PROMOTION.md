# F921. A uniform 11/5 maximum-pole gap for full width-eight saturation

Private candidate theorem, every characteristic, arbitrary Laurent order. In any hypothetical length-24 saturated full \(\langle2,2,8\rangle\) Laurent arc with error order \(m>0\), let \(b,c\) be the complete primitive residue width dimensions on the two long sides, and put \(D=6-b-c\). By F915, \(0\le D\le4\). Then
\[
        P\ \ge\ \left(2+\frac{1}{D+1}\right)m
                    \ \ge\ \frac{11}{5}m,
        \qquad
        P_i\ge2m\quad\text{for EVERY label}.
\]
This is an explicit substantial proportional gap, not the tiny tropical existence corollary, and does not prove width-eight border rank 25. It uses width promotion to remove the maximal-support hypothesis of F920. The central geometry remains F915's genuine support cap and F916's genuine first-normal cross vanishing on every test arc.

## 1. Set up a scan of test width weights

Keep a regular reference tape, separating \(W=C_0\oplus N\oplus W_1\) and \(B_0=W_1^*\), with fixed constant primitive supports (orthogonal by F875). The term "opposite" denotes C-coordinates in \(W_1\) and B-coordinates in \(C_0^*\). Neutral means the \(N\) and \(N^*\) coordinates. Test weight \(s\) scales widths on the C side with weights \(+s,0,-s\), and on the B side dually. The test stays a genuine approximation provided \(s<m\) and the fast error block \(C_0\to W_1\) has order at least \(m+s\); all other blocks lose at most \(s\). If the opposite long coefficients have order at least \(2s\) and the neutral ones at least \(s\), every long factor gains exactly \(s\), since its own primary components are primitive. After normalizing, the projected primitive widths from the test onto the old C and B primary blocks still span all of those old blocks. For rational s one may ramify. All inequalities are homogeneous, so measuring orders in the original units is harmless.

The scan starts at zero and, while dimensions have not been promoted, maintains the following conditions as s increases toward any chosen \(s_{\rm stop}<m\):
* neutral precision at least \(s\), opposite precision at least \(2s\);
* fast error precision at least \(m+s\).

The base fast-normal cancellation at \(s=0\) is F916 plus F805. Here and below a normal-tangent cancellation is a regular long-leg gauge supported on the fast block, preserving scalar poles and the overall lower error order m. It starts at the integer order of the coefficient being canceled.

## 2. Maintain the fast error precision in the open intervals

Between jet ties, neutral precision is \(>s\) and opposite precision \(>2s\), so the test primitive supports are exactly the fixed old ones. If the order-\(L\) fast coefficient has just reached the boundary \(L=m+s\) and is nonzero, the test error actually has order \(m-s>0\) (its fast coefficient is nonzero at exactly that order and no other block is earlier). F916 on this genuine test arc gives zero first-normal error on its fast cross. The order shift on that block was exactly \(2s\), so the original order-L fast coefficient has zero normal class. F805 allows canceling it in the regular reference at order L. Neutral and opposite precisions through the current weights are untouched: \(L=m+s>s\) and \(L>2s\). A zero coefficient needs no change. At a jet tie simultaneous with such a fast boundary, first resolve the tie as in the next section, then cancel if still needed. This is valid because equality in the precision lower bounds already gives a genuine test arc.

## 3. Resolve a jet tie, or increase the primitive width dimensions

At a jet tie \(s<m\), normalize the two long arrays after the test. If either complete primitive width dimension increases, switch to this genuine test tape and restart the scan at zero with its actual error order \(m'\) and maximum pole \(P'\). No width dimension decreases, since projection onto each old primary block was onto. At least one increases. Crucially
\[
              m'\ge m-s,\qquad P'=P-2s.
\]
Never infer the dimensions or the precision from a torus limit: these are the actual normalized factors after the explicit fraction-field width symmetry.

If no dimension increases, the normalized test primitive widths are graphs over each old primary block. For C write the extra maps as \(f:C_0\to N,\ h:C_0\to W_1\); for B as \(g:B_0\to N^*,\ j:B_0\to C_0^*\). Their coefficients are the respective tied terms at original orders \(s,2s\), with a missing tie giving a zero map. F875's orthogonality for this test gives, for every c and b,
\[
                 j(b)c+g(b)f(c)+b h(c)=0.
\]
Define \(M:N\to W_1\) by \(bM=g(b)\), and \(A=-h-Mf\). The following regular target-preserving width gauge is lower triangular in the original frame:
\[
 G=\begin{pmatrix}
 I&0&0\\
 -\epsilon^s f&I&0\\
 \epsilon^{2s}A&\epsilon^s M&I
 \end{pmatrix}.
\]
Apply it to C and its inverse dually to B. In C the tied neutral and opposite coefficients are \(f-f=0\) and \(h+Mf+A=0\). Its inverse has lower left block \(\epsilon^{2s}h\) and lower middle \(-\epsilon^s M\), so the two tied B coefficients are \(g-bM=0\) and \(j+g f+b h=0\). This raises BOTH corresponding precisions past the current tie. If \(s\) is half-integral but nonintegral in the original discrete valuation, the neutral tie cannot occur, \(f=M=0\), and this gauge still has integral exponents. Equivalently handle after finite ramification.

The gauge changes the fast width error block only in orders \(\ge m+s\): in the block of \(G\Delta G^{-1}\) from \(C_0\) to \(W_1\), every new contribution has an off-diagonal gauge coefficient of valuation at least s. Thus the precision already required at this step is preserved. If the modified fast coefficient ties at \(m+s\), now that the jet ties were removed, use §2 at the same s to clear it. This permits continuing the scan.

On a bounded scan interval only finitely many events are needed: opposite ties lie on the half-integer grid, neutral ties and fast coefficient orders on the integer grid, and the operations just described raise all currently tied orders. Reference gauges are of positive integral valuation; no uncontrolled iterative ramification is needed within a scan. The base equality at zero uses the old primitive supports and the original F916, with all off-primary coefficients having positive order.

## 4. Finish one scan without promotion

If the scan reaches \(s_{\rm stop}<m\) without promotion at an earlier weight, the reference precisions at that endpoint suffice, even if a tie happens exactly there. The test width gauge gives the genuine approximation of order at least \(m-s_{\rm stop}\), and both long factors gain exactly \(s_{\rm stop}\). Undoing normalization after F875 shows that in the fixed reference tape the physical long pair overlaps all have order at least \(m+s_{\rm stop}\). The reference complementary-array contraction of \(F^{-1}-I\) has this same order: in its linear part the fast block was improved to \(m+s_{\rm stop}\), off-primary factor deviations are at least \(s_{\rm stop}\), and squared errors are at least \(2m\). Thus the split rank-one completion and Sylvester force \(P\ge2m+s_{\rm stop}\), since any strictly lower pole would leave a unit matrix after completion. The individual pole lemma on the test also forces \(P_i\ge m+s_{\rm stop}\) for all i.

## 5. Induct on the missing primitive width capacity

If \(D=0\), a promotion is impossible. Scan to arbitrary rational \(s_{\rm stop}<m\) and let it increase to m in the resulting inequalities on the unchanged original pole orders. Then \(P\ge3m\) and all \(P_i\ge2m\). This also reproves F920 without its separate Smith-alignment initialization.

For \(D\ge1\), choose the endpoint \(m/(D+1)\), which lies strictly below m. If no earlier promotion, §4 gives \(P\ge(2+1/(D+1))m\). If a promotion occurs at \(s\le m/(D+1)\), its deficit \(D'\) drops by at least one, so induction gives
\[
 P=P'+2s\ \ge\ (2+1/D)m'+2s
      \ \ge\ 2m+(m-s)/D
      \ \ge\ (2+1/(D+1))m.
\]
A tie exactly at the chosen endpoint can instead simply use §4. This proves the claimed maximum bound.

For the individual bound run the separate induction with an arbitrary endpoint \(s_{\rm stop}<m\), arbitrarily close to m. If promotion occurs, \(P_i=P_i'+2s\ge2m'+2s\ge2m\) by the lower-deficit assertion. Without an earlier promotion, \(P_i\ge m+s_{\rm stop}\) for every i. In either case all \(P_i\) are at least \(m+s_{\rm stop}\) for each arbitrary endpoint. Letting \(s_{\rm stop}\) approach m in these inequalities proves every individual \(P_i\ge2m\), regardless of the initial support dimensions.

F915/F916 are indispensable geometric inputs applied to each actual test arc, not to an arbitrary artificial degeneration of its residue data. The scan is only a pole bound for possible saturated arcs, not evidence that a sufficiently large-pole arc exists or does not exist.
