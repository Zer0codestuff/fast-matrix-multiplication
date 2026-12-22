# F308 — Independent audit of D815 Frobenius and D817 entrywise signed-block forward bounds

**PASS** on `1–2 and the corresponding first two sections of D817: signed Gram derivations, local propagation, and finite-\(u\) prefactors, independently replayed without the D verifiers or numerical optimizers. D815 SHA `fcd45616c94c5886824549fc6d47d080ff4bde25acf48e540eb0727a91cac37e`; D817 SHA `7e13321f8fe8b43d2187dfed6012e429315585a6f06f1d7801bd9f5adb986eb4`. Original choices reconstructed from F303 signed coefficients, reading D's **rational weights as candidate data**; positivity recomputed by independent integer Bareiss pivots. No claim concerns any unspecified rounding model, publication, or measured accuracy.

## 1. Signed operators

- D815 weighted Cauchy applies to \(\sqrt{p_t q_t r_t}=(\sqrt{p_t/a_t})(\sqrt{a_t q_t r_t})\), with \(p_t=\langle P_A,U_tU_t^T\rangle\) and analogues. The pair frame acts on \(P_B\otimes P_Z\succeq0\), whose trace is \(\|B\|_F^2\|Z\|_F^2\). The signed Gram identity of row tensors gives \(D^{1/2}((VV^T)\circ(WW^T))D^{1/2}\), and congruence with \(D^{-1/2}\) gives the checked rational \(sD^{-1}-((VV^T)\circ(WW^T))\succ0\). No independence of block Gram entries or child errors is needed. The replay verifies 11 and 65 positive pivots (tail and macro respectively).
- D817 keeps \(|W_t[x]|\) because a fixed entry's errors can have unrelated signs, but the left/right frame vectors remain signed. After trace normalization AM–GM gives the half-sum of their two maximal eigenvalues and the rational Gram congruences use diagonals proportional to \(d_t^{-1}\) and \(d_t\), respectively. Active rows were reconstructed independently and \(w_t=1\) on each active row. Replay verifies all 24 tail and 288 macro positive pivots across the output coordinates. This is a legitimate uniform bound for each fixed scalar output entry, not an output Frobenius estimate.
- The absolute companions can be checked directly against F303's independently certified \(<30.045,<6.200\) full flattenings and \(<11.145,<4.373\) entry slices at macro and tail. Thus D815's \(31,25/4\) and D817's \(11.15,4.374\) are safe. They multiply perturbation terms only; the leading recursive child propagation legitimately uses the smaller signed frames. The first-order improvement is not a reduction of F305's absolute-kernel norm.

## 2. Three disjoint local groups and uniform recurrence

The actual inherited classical paths have at most \(2,2,6\) additions respectively through the two input transforms and the output reconstruction of a two-level macro. The two digit indices specify each original coefficient along a unique contribution to that local graph; input cancellation therefore does not justify a relative error for the *finished* linear form. The termwise \(\epsilon_2 A_t^+\) and \(\epsilon_2 B_t^+\) bounds retain this distinction. A scalar child multiplication has normalized error \(\le u\), with standard model and exact signs.

For \(\hat A_t,\hat B_t\) the rounded local inputs, and \(\widehat C_t\) the computed child outputs, insert two intermediate exact evaluations:
1. exact signed reconstruction of the exact products \(\hat A_t\hat B_t\);
2. exact signed reconstruction of \(\widehat C_t\);
3. actual rounded reconstruction of \(\widehat C_t\).

The differences are exactly the three stated groups, no overlap or omitted propagation. First group \( (2\epsilon_2+\epsilon_2^2)G\); second leading \(E_{\ell-1}g\) with the same absolute correction \(E_{\ell-1}(2\epsilon_2+\epsilon_2^2)G\); third \(\epsilon_6(1+\epsilon_2)^2G(1+E_{\ell-1})\), since child exact norm and child error are each bounded in the required output norm by the Frobenius product of the actual inputs. For D815 the Frobenius inner-product dual propagates through the exact signed output map; after taking absolute values **only** on reconstruction errors the corresponding abs-block dual follows by triangle. For D817 the single entry's dual is just its coordinate, and the same three groups work with max-entry on its child. Summing yields \(\eta=(1+u)^{10}-1\), since \(2\epsilon_2+\epsilon_2^2=(1+u)^4-1\). One-level tail analog uses \((1+u)^5-1\).

For rounding level \(u\le u_0\) the exact recurrence \(E_\ell\le fE_{\ell-1}+\eta G,\ f=g+\eta G\), gives \(E_\ell\le f^\ell(E_0+\eta G/(f-1))\). In replay I bound the denominator by the fixed \(g-1\) and use monotonicity of the polynomial \(\eta/u\) on \(u>0\). For the odd tail I use the exact \(u[g_1+\eta_1G_1]+\eta_1G_1\) term and divide the final prefactor by the claimed per-level base; no implicit \(Lu\ll1\) is introduced. Exact checks give:

| output norm | \(u_0\) | certified base | even prefactor divided by \(u\), upper | odd analogous upper |
|---|---:|---:|---:|---:|
| Frobenius | \(2^{-10}\) | 4.585 | \(<16.797\) | \(<11.415\) |
| Frobenius | \(2^{-8}\) | 4.686 | \(<17.007\) | \(<11.273\) |
| max-entry | \(2^{-10}\) | 2.963 | \(<15.607\) | \(<13.536\) |
| max-entry | \(2^{-8}\) | 3.020 | \(<15.801\) | \(<13.409\) |

All inputs have Frobenius normalization. The table validates the respective 17,18,17,17 stated constants; displayed decimals are outward roundings of exact comparisons. Distinguish the F303/F305 exact absolute kernel and different macros (e.g. F307), which are not claimed to have these signed rates without their own frame proof. No rerun of scout, optimizer, or prior-art census.

Replay `f308-replay/check_signed_forward_delta.py` and exact result JSON. No publication.
