# F417 — Sixteen-site geometric CW contrast using a four-slot cross-shift identity

For fixed arity **16**, every sufficiently large w and any prescribed prime p, there exist balanced weighted **integer** tensors in the F383 weight-two CW class (sixteen modes, each of dimension \(w+2\)), concise in characteristic zero and p, with
\[
        \underline R_{\overline{\mathbb F}_p}=w+2,\qquad
        \underline R_{\mathbb C}\ge 8w+2+\lceil8w/385\rceil.
\]
Base split also attains the first rank. These are weighted integers, not literal 0/1 targets or MM ranks. This lowers the arity from F415 (128) and F416 (32); the real-versus-complex literal five-site result F412 is separate. The common-isotropic, Hermitian-energy, pencil-converse and lattice-density parts are exactly F411/F415; here we change the two pinching families and verify the overlap by a four-slot sign/anticommutator argument.

Work with the Hermitian degree-four expander of [Hastings](https://arxiv.org/abs/0706.0556): paired conjugations by \(U,V,U^\dagger,V^\dagger\) have traceless norm ≤\(\kappa=7/8\) in all sufficiently large w. On the doubled \(\mathbb C^{2w}\) denote their first two symplectic doubles by A and B, and use \(P=\operatorname{diag}(iI,-iI)\), \(J_0=\begin{psmallmatrix}0&I\\-I&0\end{psmallmatrix}\). Here A and B are paired **only in the proof of the gap**, not in the actual Walsh slots.

Take \(G=\mathbb F_2^3,\ C=\{x_1=0\}\). On C put the four signed identities \((-1)^{x_2x_3}I\), and on the other coset put A,B,P,J₀ in any order. Run the F415 Walsh–diagonal–Walsh transform on these eight slots. Its overlap at shift h is \(K_h(Y)=\frac18\sum_x U_x^\dagger YU_{x+h}\).

**Nonzero shifts.** If h∈C is nonzero, the four identity contributions cancel (the quadratic polar is nonzero on C), so the remaining norm is ≤1/2. If h∉C, each pair has an identity-sign end and exactly one of the four other unitaries. Collecting both directions gives \(K_h(Y)=(S_h^\dagger Y+Y S_h)/8\), where \(S_h\) is a signed sum of A,B,P,J₀. Since P and J₀ are skew-Hermitian unitary and anticommute, \(\|P\pm J_0\|=\sqrt2\), independent of signs. Thus \(\|K_h\|\le(2+\sqrt2)/4<7/8\) for such h. No random cross-shift estimate is needed.

**Zero shift.** Signed identities now contribute \(4I\) on operator space. Offdiagonal blocks are invariant under all five action types; conjugation by P is minus identity so their norm is ≤\((3+1+2)/8=3/4\). On the traceless scalar difference of the two diagonal blocks J₀ gives a minus sign, yielding eigenvalue \(6/8\). On the diagonal traceless blocks let \(\mathcal A,\mathcal B\) denote conjugation by \(A^\dagger,B^\dagger\) respectively. These are unitary operators on that Hilbert–Schmidt space and
\[
 \operatorname{Re}\langle x,(\mathcal A+\mathcal B)x\rangle
       \le 2\kappa\|x\|^2
\]
from the four-paired expander bound (in each diagonal block, including the conjugate representation on the second). Therefore
\[
   \|(4I+\mathcal A+\mathcal B)x\|^2
      \le (20+16\kappa)\|x\|^2 =34\|x\|^2.
\]
The remaining P,J₀ terms contribute norm≤2, so the averaged norm is ≤\((\sqrt{34}+2)/8\le47/48\), using \(\sqrt{34}<35/6\). Thus the overlap on traceless operators is at most \(47/48\). No assumption is made that the unpaired two-unitary average itself is a quantum expander.

The F415 energy with N=16w says \((1-\rho)(N/2-\delta)/4\le2\delta\). With \(1-\rho\ge1/48\) this gives \(385\delta\ge8w\). The algebraic CW realization and integer congruence choice carry over, preserving all mode widths. No claim is made that 16 is minimal.

Local exact toy replay: python3 f417-replay/verify_eight_slot_overlap.py. Gaussian-dyadic phase/rotated-phase unitaries give all eight zero/nonzero shifts and all 16 single-entry operator probes over the exact dyadic register, including the cross-shift identity and cancellation. The dimension-uniform spectral bound relies on the analytic paired expander as above, not on the toy.

