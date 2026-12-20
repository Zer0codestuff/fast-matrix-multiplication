# C735 · C734: con orientamento relativo uguale il pencil YZ deve essere equilatero

Nella carta aperta C734 (coordinate β=X,w=Y,g₂₀=Z, tutte nonzero e tre fattori indipendenti), la restrizione al piano X=0 allinea le tre direzioni dei due blocchi mediante il ciclo ρ, quindi non cambia la loro orientazione relativa. Scrivi su quel piano `(u_i(Y+r_i Z))`, `(v_i(Y+r_i Z))`. Tutti u_i,v_i nonzero e i tre r_i sono distinti (in C734, `r=(1,1/q,p/q)` e p≠1, q≠1, p≠q). La vera parte esterna è la direzione Y. Le righe di H su di essa hanno le sole componenti in β per C733, perciò `H(Y,Y)=H(Y,Z)=H(Z,Y)=0`.

Se stesso orientamento, chiama `P_i=Γ_f u_i u_{i+1}+Γ_g v_i v_{i+1}`. Le tre uguaglianze sono

```
Σ P_i=0,    Σ P_i r_i=0,    Σ P_i r_{i+1}=0.
```

Il determinante a segno è `r₁²+r₂²+r₃²−r₁r₂−r₂r₃−r₃r₁`. Se fosse nonzero, tutti P_i sarebbero zero, e i tre rapporti `v_i/u_i` coinciderebbero (prodotti a coppie uguali) in t con `t²=−λ`. La cubica sul piano X=0 si cancella e impone però `t³=−λ`; dunque t=1, λ=−1, impossibile. **Dunque stesso orientamento forza il determinante zero**, che in C734 si traduce nel conico `p²+q²+1−pq−p−q=0`. È “equilatero” nel senso che i tre rapporti distinti sono un'immagine affine di 1,ω,ω² su C, non un'affermazione di positività o realtà. Il conico non chiude l'orientamento opposto, dove la parte skew usa le differenze dei prodotti anziché le somme.
