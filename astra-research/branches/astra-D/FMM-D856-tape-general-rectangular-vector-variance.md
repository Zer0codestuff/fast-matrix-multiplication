# D856 — Tape-general rectangular variance exponent with square-root vector overhead

Let \(U_i\in\mathbb R^{a\times b},V_i\in\mathbb R^{b\times c},W_i\in\mathbb R^{c\times a}\) be any fixed real-coefficient exact bilinear formula of length \(r<abc\) for \(\langle a,b,c\rangle\), in physical cyclic order. Require nonzero terms (remove zero ones). Define
\[
  \Phi=\sum_i\|U_i\|_F^2\|V_i\|_F^2\|W_i\|_F^2,\qquad
  \Psi=\sum_i\|U_iV_i\|_F^2\|W_i\|_F^2,\qquad
  A_*=\Phi/(acb^2),\quad B_*=\Psi/(acb^2).
\]
There is an exact-linear randomized vector-lift implementation of its depth-\(k\) recursion on \(\langle a^k,b^k,c^k\rangle\) with the following properties. Choose \(s\) a power of four within a bounded ratio of \(\sqrt{k}\), with its lower threshold a constant of the tape. It costs \(s r^k\) nominal real scalar products and \(O_{\mathrm{tape}}(s\log(2s)r^k)\) exact scalar linear operations. Under independently centered leaf multiplication rounding of relative variance at most \(w^2\), the Frobenius RMS upper is
\[
   O_{\mathrm{tape}}\!\left(
      \frac{w\|A\|_F\|B\|_F}{\sqrt{s+2}} A_*^{k/2}\right).
\]
Under true independent adjacent-neighbor binary SR, \(w\le1/16\) with no exponent-range restrictions, this is sharp in worst input up to fixed tape-dependent constants **for the specified algorithm**. It is not a minimax law over all implementations, a rank improvement, a claim on rounded linear arithmetic in full generality, or a wall-clock claim. When the stochastic factor \(A_*\le1\), the upper even yields uniformly bounded or decreasing normalized exact-linear RMS. This may fail under rounded linear arithmetic; exact central linear stages and higher precision must not be conflated.

The central application is that *all exact multiplication-saving tapes* have the spectral gap needed by the coupled energy argument, and for this architecture the limiting variance exponent depends on the single squared-energy invariant \(\Phi\) (while \(\Psi\) governs the transient and the ancilla constant). Different gauges of the same tensor can yield very different values of \(\Phi\). This is separate from known deterministic \(\ell_{p,q}\) and Frobenius growth factors.

## 1. Strict overlap gap follows from multiplication saving

The elementary inequality \(\Psi\le\Phi\) follows termwise by \(\operatorname{Tr}(U_i^\top U_i V_i V_i^\top)\le\operatorname{Tr}(U_i^\top U_i)\operatorname{Tr}(V_iV_i^\top)\). If equality held in the sum, equality would hold in each term. For nonzero PSD factors \(P=U_i^\top U_i,Q=V_i V_i^\top\), attaining \(\operatorname{Tr}P\operatorname{Tr}Q\) forces the top eigenvalue of Q equal to its trace, hence Q rank one, with P supported on its image. Thus \(U_i=p_i t_i^\top,\ V_i=t_i q_i^\top\) after absorbing scales into \(p_i,q_i\). Combine the tensor coordinates into the grouping
\[
    (\text{A outer row},\text{A middle},\text{B outer column})\
     \big|\ (\text{output row},\text{B middle},\text{output column}).
\]
Every such term flattens to a rank-one matrix: row-side vector \(p_i\otimes t_i\otimes q_i\), and column-side vector built from \(t_i\) and \(W_i\). In this same grouping the matrix multiplication coefficients are the identity of size \(abc\) (the cyclic W convention only changes storage order for its two indices). Its matrix rank is therefore at most \(r\), contradiction. This proves \(B_*<A_*\). A dimension \(1\) cannot give a multiplication-saving formula, since an ordinary tensor flattening then has rank \(abc\), so all dimensions in the theorem are at least 2.

Standard linear work on rectangular recursion respects the count stated above: in fact \(r>\max(ab,bc,ac)\) when \(a,b,c\ge2\). For instance if \(r=ab\), full A-mode flattening forces the \(r\) A-components to form a basis, so a dual evaluation would isolate a nonzero rank-one slice in the other two modes. Every nonzero A-slice is \(B\mapsto AB\), of rank \(c\,\operatorname{rank}(A)\ge c>1\); contradiction. Use cyclic symmetry for the other two bounds. The linear work sums over \((ab)^j,(bc)^j,(ac)^j\) locations with \(j\) levels remaining at \(r^{k-j}\) nodes, each with \(O_{\mathrm{tape}}(s\log(2s))\) linear work.

## 2. A finite design in non-power-of-two central dimensions

Use the vector-pairing (D853) embedding and contraction. The outer signed permutations on the a and c physical axes have the same second-moment proof. The central size is \(D=bs\), with \(s\) still a power of four but \(D\) not necessarily a power of two. There is a fixed rational orthogonal \(V\) of dimension b with
\[
 \Omega(V)=\sum_{ij}V_{ij}^4<3b/(b+2).
\]
Indeed the orthogonal discrete sine basis with entries bounded in magnitude by \(\sqrt{2/(b+1)}\) has \(\Omega\le2b/(b+1)<3b/(b+2)\) for \(b>1\). Rational orthogonal matrices are dense in real orthogonal matrices: decompose into plane rotations and exact signs and approximate each plane rotation on the rationally parametrized unit circle. Use any sufficiently accurate fixed rational approximation; b is a constant of the input tape. Write \(G=V\otimes \mathrm{Walsh}_s\) with normalized dyadic Walsh on the s dimension. Then \(\Omega(G)=\Omega(V)\) by multiplicativity (the normalized Walsh has fourth mass one). All operations can be exact real/rational linears, even if a fixed entry of V is non-dyadic.

Take \(H=L U\) with independent uniform signed permutation \(L\) on D coordinates. The inner basis \(U\) is I with probability
\[
 t=\frac{3D/(D+2)-\Omega(G)}{D-\Omega(G)},
\]
and otherwise \(G L_0\) with an independent uniform signed column permutation \(L_0\). This rational probability is in \([0,1]\). A row sampled uniformly, then averaged over these choices, has its even quartic pattern symmetric in the coordinates and mass \(\mathbb E\sum_i u_i^4=3/(D+2)\); its odd moments vanish. Indeed the flat formula in D851 is only one possible source of this exact row mass: since \(\|u\|^4=1\), exchangeability also fixes the distinct-coordinate square-square moment. Thus the whole symmetric and skew conjugation formula of D854 §3 follows unchanged. Multiplication by G is a length-s fast Walsh per b slice, followed by a fixed b-by-b map per Walsh position, at cost \(O_{\mathrm{tape}}(s\log(2s))\), not dense D-dimensional multiplication. The last geometric leaf uses the ordinary length-s axis/Walsh mix of D854.

## 3. Coupled state with either sign of the central mixing coefficient

Use \(P_l,T_l\) from D854: expected path-weighted squared-input-norm product, and max of expected path-weighted squared partial pairing over all subsets of remaining contracted physical digits. The subset max is outside expectation and the sum. Write \(D=bs,\ H_+=(D-1)(D+2)/2,\ H_-=D(D-1)/2\) and
\[
  z=\frac{s(\Psi-\Phi/b)}{ac\,H_+},\qquad
  C_s=\frac{s}{ac}\max\!\left\{
       \frac{(\Phi+\Psi)/2-\Psi/b}{H_+},
       \frac{(\Phi-\Psi)/2}{H_-}
       \right\}.
\]
Both \(|z|\) and \(C_s\) are \(O_{\mathrm{tape}}(1/s)\). D854's setwise argument needs only the two aggregate energies: the weighted trace-square mass of \((uv^\top)\otimes I_s\) is \(s^2\Psi\), while its weighted traceless symmetric and skew masses are \(s((\Phi+\Psi)/2-\Psi/b)\) and \(s(\Phi-\Psi)/2\). The external sign/cross suppression contributes \(1/(ac)\). The reshaped product contracting only the selected future digits still bounds the raw \(M\) energy by \(P_l\); identifying the current physical and ancillary copies in M gives the parent subset \(J\cup\{d_0\}\). Hence
\[
 T_{l+1}\le C_s P_l+B_* T_l.
\]
The product-of-input-norms computation gives the exact
\[
 P_{l+1}=(A_*-z/D)P_l+z I_l,
\]
where \(I_l\) is the same expected weighted \(I_{\{d_0\}}\) and lies in \([0,T_l]\). This follows by the symmetric conjugation twirl applied to the two trace-one input Gram matrices and the two tests \(U_i^\top U_i\otimes I_s,V_iV_i^\top\otimes I_s\) (scalar part \(\Phi/(acb^2)\); traceless part as above).

If \(z\ge0\), \(P_{l+1}\ge(A_*-z/D)P_l\). The upper Lyapunov form \(L=P+\beta T\) with \(\beta=z/(A_*-B_*)\) satisfies \(L'\le(A_*+\beta C_s)L\); the coefficient of \(\beta T\) in the upper expansion is exactly \(A_*\) and thus dominated. This sandwiches energy growth with relative \(O_{\mathrm{tape}}(s^{-2})\) deviations.

If \(z<0\), one has \(P_{l+1}\le(A_*-z/D) P_l\) and \(P_{l+1}\ge A_*P_l-|z|T_l\). Use the **lower** Lyapunov form \(L=P-\gamma T\), with \(\gamma=2|z|/(A_*-B_*)\). For sufficiently large s, \(\gamma\le1/2\), and \(A_*-\gamma C_s\ge(A_*+B_*)/2\). The lower recurrence is
\[
 L'\ge (A_*-\gamma C_s)P-(|z|+\gamma B_*)T
     \ge (A_*-\gamma C_s)L .
\]
The last step uses \(|z|+\gamma B_*=\gamma(A_*+B_*)/2\) and \(T\ge0\); this sign is essential. As \(0\le T\le P\), lower bounds on L give lower bounds on P, with initial \(L_0\ge P_0/2\).

Since \(A_*>0\) is fixed, in either branch the terminal squared path energy is between constant multiples of \(P_0 A_*^k\) when \(s\ge\sqrt{k}\) and above the fixed tape threshold. Choose \(s\) as the least power of four satisfying these finite inequalities; this is \(\Theta_{\mathrm{tape}}(\sqrt{k})\). The final leaf twirl gives between \(1/(s+2)\) and \(3/(s+2)\) times the leaf energy as expected squared scalar product sum (D854). The upper variance follows by independent/conditionally orthogonal leaf rounding and exact linear reconstruction. For the lower on this implementation, use any fixed nonzero embedded input pair and average a common scalar B-scale \(\zeta\in[1,2]\) to apply the complete-cell D851 phase argument leafwise. The common scale does not change any path gauge or linear weights. It retains at least a \(3/64\) fraction of the preceding conditional-squared mass, normalized by scale, for some \(\zeta\). This lower uses the ideal normal-range binary format and true adjacent stochastic neighbor rounding; not all variance-only models have positive noise.

For example, the simple public Strassen 2-by-2 plus the last inner-coordinate outer product gives a \(\langle2,3,2\rangle\) exact tape with \(r=11<12,\Phi=36,\Psi=24\), so \(A_*=1\). In this shape family the exact-linear rounding RMS bound stays dimension-free and decays like \(k^{-1/4}\) under the stated model. In a contrasting gauge on the same tape, keep \(\Psi=24\) while changing \(\Phi\) to \(199683/128\), so \(z<0\); the signed lower proof is not a vacuous sign case. For square tapes the balanced rank-seven Strassen (D846) has \(A_*=25/18\) per twofold level; its two-level tensor square has \(A_*=(25/18)^2=625/324<2\) but uses 49 products per 4-fold macro, compared with DPS48's \(A_*=2\) and 48 products. This is a genuine rank-versus-stochastic-growth tradeoff, not one method beating the other on both criteria.

## Reproduction and attribution

verify_D856_general_rectangular_vector_lift.py and verify-D856-general-rectangular-vector-lift.json verify two full exact rectangular tensor identities, the rational central-axis mixture at b=3 with s=1,4,16, and the explicit Lyapunov inequalities for both transition signs (including deliberately invalid small-s negative case that the threshold excludes). D851/D854 carry the underlying exact twirl/partial-trace replay. The generalized proof does not rely on the fixture counts.

Related primary work includes [Demmel–Dumitriu–Holtz–Kleinberg, Fast matrix multiplication is stable](https://arxiv.org/abs/math/0603207), [Malik–Becker RandABC](https://arxiv.org/abs/1905.07439), and [Dumas–Pernet–Sedoglavic, Towards automated generation of fast and accurate algorithms for recursive matrix multiplication](https://arxiv.org/abs/2506.19405). Stability of near-optimal algorithms, deterministic worst-case norm control, growth measures, and physical randomization are not introduced here. The present scoped result is the exact-linear stochastic rate attached to a *given* tape with polylogarithmic vector overhead and the proof that a coupling gap required for the quadratic overhead law holds for every genuinely multiplication-saving tape. No global literature-priority conclusion without independent review.

