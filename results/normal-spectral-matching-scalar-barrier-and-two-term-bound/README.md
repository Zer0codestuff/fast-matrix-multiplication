# Two-term 32/17 upper bound and sharp 373/200 nonradial scalar relaxation barrier for SP-07

27 December 2026. For equal-size complex normal matrices $A, B$ with optimal eigenvalue matching distance $d_\infty(A, B)$ and numerical radius $w(E) = \max_{\Vert x \Vert = 1} |x^* E x|$:

**Main results:**

```math
d_\infty(A, B) < \frac{32}{17}\, w(A - B) \le \frac{32}{17} \Vert A - B \Vert \approx 1.882353 \Vert A - B \Vert,
```

```math
\frac{373}{200} = 1.865 \le C_{\rm sc} < \frac{32}{17} \approx 1.882353,
```

where $C_{\rm sc}$ is the exact optimal constant of the full scalar overlap relaxation retaining the real overlap $F(u) = \operatorname{Re}\langle x, e^{i H_B(u)} e^{-i H_A(u)} x \rangle$, its 2D nonradial angular speed bound $\operatorname{Lip}(\arccos F) \le w(A - B)$, initial value $F(0) = 1$, and planar Fourier gap on the open unit disk (including when restricted to **finite real trigonometric sums** on the plane).

- **Two-term elementary universal bound ($32/17 \approx 1.882353$):** Uses a two-term polynomial radial test built from $(1 - z^2)^2$ and $(1 - z^2)^3$ together with a second-order dynamic programming certificate using a shared uniform coupling over $64,000$ cells and $238$ angle states (certified margin $> 1/2500$).
- **Sharp nonradial and finite-sum scalar relaxation barrier ($C_{\rm sc} \ge 373/200 = 1.865$):** Constructs a certified 141-radius signed Bessel obstruction $h(t) = \sum_j w_j J_0(\rho_j t)$ verified via exact integer degree-36 ODE residual bounds across $1,800$ steps ($3,442$ exact positivity cells) plus a Sonin-Polya tail certificate for $t \ge 900$. Section 5 establishes exact duality for $C_{\rm sc}$, a two-sided convergent rational approximation procedure, and a rigorous torus $\operatorname{sinc}^2$-periodization proving that the infimum is unchanged over finite nonradial planar trigonometric sums.
- **Combined sandwich with the companion 1.882 upper bound:** Together with [normal-spectral-matching-tight-sandwich](../normal-spectral-matching-tight-sandwich/README.md) ($C_{\rm sc} \le 941/500 = 1.882$), this pins the entire nonradial planar and finite-sum scalar relaxation constant inside $[373/200, 941/500] = [1.865, 1.882]$ (width $0.017$, tightening the planar barrier from $7/4 = 1.75$ and the 1D angular barrier from $73/40 = 1.825$).

- [Full proof, duality argument and exact certificates](PROOF.md)
- Exact checks: run `bash replay.sh` to verify `SHA256SUMS` and compare `python3 -IB verify.py` byte-for-byte against `verified.txt` (exact integer/rational arithmetic certifying both the 64,000-cell dynamic program and the 141-radius Bessel ODE and Sonin tail bounds; refuses `-O` and `-OO`).

Scope and limits: the exact matrix matching constants $C_{\rm normal}$ and $C_w$ remain open. Theorem 2 proves a sharp barrier ($C_{\rm sc} \ge 1.865 > \pi/2$) for the scalar overlap relaxation and does not imply a lower bound on $C_{\rm normal}$.
