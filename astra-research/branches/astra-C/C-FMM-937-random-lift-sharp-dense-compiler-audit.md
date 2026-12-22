# C937 — Independent permutation-lift audit and matching naive-scale dense-call lower bound

**Audit result:** B's exact lift rule, all three parameter choices, and the original \(K_{t,t}\)-free existence/comparison pass. A stronger (and independent) comparator below reaches \(\Omega(Ew)\), tight up to constants in the fully charged physical-coordinate dense-call model. This is a comparator of product counts, not a lower bound for arbitrary tensor rank, arbitrary selected-entry algorithms, the total arithmetic of the RR construction, or a priority claim.

## 1. Audit of B's transfer and growth constants

For each old matching, a tag c chooses an entire lifted matching: left vertex tags all c, matched right vertex tags \(\sigma_{ij}(c)\) possibly different for each original matching position. Distinct projected vertices give distinct lifted vertices, and an output edge has exactly one original matching and left tag. A crossed bank monomial \((i,\ell;j,\ell')\) must pull the right tag from the selected position containing j, not from its pair with i, so \(D^2\) is the correct safe charged bank price. It also handles pairs not on the original mask and on-base-mask pairs not on the lift. The exact ordered identity is unchanged, with D-fold private count and relative lifted bank budget \(DB/|E_0|\).

I recomputed the exponent choices from the ordinary-divisor role counts and enumerators. Binary \(a\gamma/2=.0040531120\), bank exponent \(-.0032451324\) for the asserted \(\delta=.008\), also \(-.0012451324\) at .010. Ternary gives \(a\gamma/2=.0040133333\), bank exponent \(-.0008609263\). Other odd p: \(p(a\gamma/2-\alpha)=.275/(2\cdot12.2)-1/90>.0001593\), and multiplying the bank exponent by p, \(\tau>.9\) gives at most \(2/90+1/40+(.275-.9)/12.2<-.004\). All margins absorb rounding and constant palette to the Hth power once the label degree is large depending on p only. Note the charged \(w^2\) uses the **actual** width, not the optional larger cap \(p^d\), so the small new rates are admissible without requiring the historical unlifted rate. The even-code rounding occurs globally; all input/output tags and labels remain separate from the data coefficients.

A lifted \(K_{t,t}\) indeed needs t distinct projections on each side because two distinct fibers of one base vertex cannot have a common lifted neighbor via a bijection on its incident base edge. Thus t² distinct base edges prescribe independently one shift each. A tagged candidate has the claimed probability \(D^{-t^2}\), and the stated t makes the crude union bound vanish. Projecting polynomial evaluations from an extension to a prime-power tag vector space preserves t²-wise uniformity, provided distinct base-edge names are used and the extension degree is at least the required tag degree (automatic if the extension size is chosen at least \(\max(D,|E_0|)\)). \(D=1\) is not part of this existence argument. The \(K_{t,t}\)-free lane accounting is correct, and one may allow physical-coordinate maps independently linear on each row/column and arbitrary output mixing after the calls, not just literal lane chunks, by the pair projection in C908/C935.

A simple deterministic-existence comparison strengthens B's \(K_{t,t}\) compiler exponent: count the average degree on the larger side, giving \(e_c\le(t-1)A+C_t B A^{1-1/t}\) for \(A\ge B\). With \(a=\log_h A,b=\log_h B\), C934's exact dense bound gives
\[
 \log_h\frac{B A^{1-1/t}h}{R_c}
 \le 1-\frac{a+b}{2t}-(1-(a+b)/4)_+^2
 \le (1-1/t)^2.
\]
Use the independent input flattening on the first term, cap \(h\) to \(w\), and sum the projected lane budgets. This is \(\Omega_t(E w^{2/t-1/t^2})\); \(t=2\) recovers C935. The next comparison usually gives more.

## 2. Stronger random-permutation comparison

Let a simple base graph be arbitrary, \(\max(|L|,|R|)D=N\ge2\), and choose its edge permutations **independently uniformly**. Write E for the lifted output count. Fix sets of physical vertices of sizes A,B. For a base edge with \(\ell_e,r_e\) selected endpoint tags let \(X_e\) be its number of counted lifted edges. For \(j\ge0\), choosing j selected left tags and requiring their distinct images to land among the selected right tags proves
\[
 {\mathbb E}\binom{X_e}{j}
   =\binom{\ell_e}{j}\frac{(r_e)_j}{(D)_j}
   \le \binom{\ell_e}{j}(r_e/D)^j
\]
(with terms outside the valid range set to zero). For \(z>1\), summing the binomial identity gives
\[
 {\mathbb E}z^{X_e}\le(1+(z-1)r_e/D)^{\ell_e}
                  \le e^{(z-1)\ell_e r_e/D}.
\]
The edge permutations are independent even when base edges share endpoints. Also \(\sum_{e}\ell_e r_e\le AB\) by nonnegativity (any absent edges only remove terms). Markov's inequality and a union over all physical vertex sets show that with failure probability at most \((N^{-2}/(1-N^{-2}))^2\), **every** nonempty rectangle obeys
\[
 e_c\ \le\ \frac{(z-1)AB/D+3(A+B)\log N}{\log z}.
\]
Indeed the fixed-rectangle failure is at most \(N^{-3(A+B)}\); there are at most \(N^{A+B}\) rectangles of those sizes; sum the two finite geometric series. The same chosen z applies to all rectangles, even if selected after reading the realized lift.

For width w take \(z=1+D\log N/w\), so
\[
 e_c\le\frac{\log N}{\log(1+D\log N/w)}
       \left[AB/w+3(A+B)\right].
\]
In a charged dense call of rank \(R_c\), \(R_c\ge AB\) and \(R_c\ge\max(A,B)h'\), \(h'=\min(h,w)\), by flattenings, even if the actual lane maps have smaller rank. This gives
\[
 \frac{e_c h'}{R_c}\le
   7\,\frac{\log N}{\log(1+D\log N/w)}.
\]
Arbitrary physical rowwise/columnwise lane maps, call overlap, extra off-mask outputs and arbitrary linear recombination do not affect the per-edge projection \(\sum_c e_c h'_c\ge Ew\). Therefore the total price is at least
\[
 \max\left(E,\frac{Ew}{7}\frac{\log(1+D\log N/w)}{\log N}\right).
\]
In particular, at \(D/w\ge N^\varepsilon\), it is \(\Omega_\varepsilon(Ew)\); computing every required dot product individually is the matching trivial upper in this compiler. B's binary/ternary example has \(D\simeq Q^{.008 H}\), \(w\simeq Q^{.004H}\) and \(N=Q^{H+S}D\), so the condition holds uniformly on any range \(S=O(H)\) (including coupled \(S=1,H\ge2\), or actual affine tensor-power bases \(S=H\)). For \(p\ge5\), \(\delta=1/(40p)>1/(90p)=\alpha\) works too at fixed p. On those same lift instances the transfer gives \(E(1+o(1))\) ordered products over arbitrary data rings. This is a separation of order w against the compiler, even on bases whose unlifted vector-mask formula was only a rederivation of prior dense work.

The high-probability statement is for uniform permutations, **not** for independently shifted tags; the factorial moment uses uniform sampling without replacement. It suffices for existence, or for a deterministic finite search over all lifts and rectangles (no preprocessing bound, no claim of efficient derandomization). Random lifts of graphs themselves are established; e.g. [Brito–Dumitriu–Harris](https://doi.org/10.1017/S0963548321000249), §1.2.

## 3. Matched primary comparisons and limitation

[Uznański's dense thin theorem](https://github.com/izulin/thinmatmul) is a stronger prior baseline for the **unlifted** vector family, by C933's explicit output rectangles. The new lower applies even if someone repairs an attempted reduction by using overlapping rectangles, mixing lanes at each physical vertex, allowing extra outputs, or tiling unevenly; it does not apply to a new dense-method specialization that changes the internal gate list.

[Alman–Vassilevska Williams Thm. 1](https://arxiv.org/html/2610.06783v1) and [Karingula–Lovett Thm. 2.1](https://arxiv.org/html/2610.15663v1) cover arbitrary specified outputs in bounded-integer total time, so must not be conflated with coordinate-rectangle compilers or ignored as relevant prior art. A matched instance is binary/ternary \(\alpha=.004,\delta=.008,S=H\): \(N=Q^{2.008H+o(H)}\), \(E=N^2/Q^{(1.008+o(1))H}\), width \(w=Q^{(.004+o(1))H}\). The Alman–VW \(N\ge w^{18},E\le N^2/\sqrt{w}\) hypotheses hold, but its stated first bound \(N^2/w^{.063}\) is polynomially over E. For Karingula–Lovett, the allowed \(k\) satisfy \(81\le k\le 83\) for large Q, and \(k^{\lceil\log_2 w\rceil}=Q^{(.026+o(1))H}\) or smaller. Hence all terms \(\min(E,N^2/k^j)\) in their detailed published estimate actually equal E, yielding the explicit summed ceiling \(E7^{\lceil\log_2w\rceil}\), not a certification of leading E. This arithmetic-vs-product comparison is only a comparison of the stated guarantees, not a lower bound on, or exclusion of future specializations of, those non-rectangle algorithms.

No result here changes a dense exponent or establishes near-output-size **total arithmetic** for the lift. Output flattening gives E as an exact rank lower over every field; the leading-one RR lift bound is about exact multiplies over every associative unital data ring.

