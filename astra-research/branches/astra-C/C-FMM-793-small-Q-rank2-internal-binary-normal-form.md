# C793 · Binaria Q interna corrispondente: Gram discreto e blocco puro a rank≤3

Piccolo Q ripetuto binaria+cubo con v_R≠0 e H_Q rank2, singleton P a proiezioni indipendenti. Siano h=x₀ e k=y₀ le pure in L,K. Scrivi a=β_Q(k,·) pura X e b=β_Q(·,h) pura Y, s=kh. Da H_Q(k,·)=a, H_Q(·,h)=b, si ottiene
`f=c b+αv, g=d a+γv, H_Q=c b⊗v+d v⊗a+e v²,` dove `c v(h)=d v(k)=1, e=α+γ+1=−cd s`. Le pure h³,k³ danno `α²+α+1/3=γ²+γ+1/3=0`. Infatti su h la coppia attiva ha valori α/c,−(α+1)/c e su k è duale. Quindi s=0 ⇔ radici opposte, s≠0 ⇔ α=γ. La carta incrociata (s=0) resta distinta.

## h,k fisicamente accoppiati (s≠0)
Normalizza s=1, scegli basi h,k e assi opposti x,y corrispondenti. Pongo
`v=h*/c+k*/d+U x*+V y*+n, n∈R*\setminus0`.
La famiglia Q-active (due slot per C787) ha spazi di supporto
`A_Q=span(y*,k*−d v), B_Q=span(x*,h*−c v)`,
esattamente da `S_Q=y*⊗x*+(k*−dv)⊗(h*−cv)`.
Le altre tre sono P-only. Chiama u,w le forme interne della singleton P, `F=x*+u,G=y*+w`; r_u,r_w,r_n i duali di traccia. Indica `L_P=ker b_{P-only}, K_P=ker a_{P-only}`. L_P è la controimmagine di A_Q tramite S_P(·,z) poiché tutte cinque le P-attive sono indipendenti, e K_P la controimmagine di B_Q. Dato che ciascuna dimensione è 4, la condizione risultante nella soluzione delle coordinate è identità. Esplicitamente con r=z_R e (p,q)=H_P (F(z),G(z))ᵗ:
`r=p r_u+q r_w+c z_k r_n, z_y=p+c z_k U, z_x=(H_P^{-1})_{11}p+(H_P^{-1})_{12}q-u(r)`.
L'equazione `q` deve essere automatica, quindi `(H_P^{-1})_{21}=1+⟨u,w⟩, (H_P^{-1})_{22}=⟨w,w⟩, U=−⟨w,n⟩`. Per trasposizione anche `(H_P^{-1})_{11}=⟨u,u⟩, V=−⟨u,n⟩`. Con ξ=(H_P⁻¹)₁₂−⟨u,w⟩, `ξ≠1` per lo skew singleton, e
```
L_P = span(r_u+y, r_w+ξx, h, k+c(r_n+Vx+Uy))
K_P = span(r_u+ξy, r_w+x, k, h+d(r_n+Vx+Uy)).
```

Ora r_u+y appartiene al kernel B di **tutte** le cinque; r_w+x al kernel A di tutte (la forma v è zero su entrambi). Le pure cubiche sono vere zero e raw Q zero, quindi le loro immagini raw P sono due radici: H_P⁻¹ e_x e H_P⁻ᵀ e_y. Come C789 forza F,G a due differenze delle tre centrate. Dagli ordini T(h,r_u+y,r_u+y) e T(k,r_w+x,r_w+x), dove per ciascun ordine tutte le b o tutte le a sono zero sui tre ingressi, e raw P,Q spariscono, segue rispettivamente (r_u)₂₁=(r_w)₁₂=0. Quindi tornano le due triangolari e tutte le coordinate discrete di H_P⁻¹ salvo ξ (ora determinato dal parametro κ via ξ=1∓3κ, non da λ), con (r_u)₁₁,(r_w)₁₁ entrambi nonzero.

## Blocco a una rotazione con Q completamente assente
Prendi centro `t∈span(P,R')`, `R'={r−n(r)(ch+dk):r∈R}` (entrambe le famiglie ordinarie Q annullano R'), primo argomento `z∈L_P∩ker A_Q`, secondo `w∈K_P`. Tutte le rotazioni Q muoiono: la prima tramite a_Q(z)=0, le altre tramite b_Q(t)=a_Q(t)=0. Per le tre P-only sopravvive esclusivamente a_i(z)b_i(w)g_i(t). Quindi tolto **soltanto** il raw P,Q dal blocco 2×4×4, il flattening centrale ha rank ≤3. Le direzioni al primo argomento si possono scegliere
`r_w+ξx−c(ξ−1)U h` e `k+c(r_n−U r_u+Vx)−c²(⟨n,n⟩+2UV)h`.
Un programma esatto può quindi eliminare i casi usando un blocco senza più incognite di gambe/centri ordinarie. È un vincolo necessario, non ancora esclusione.
