# C805 · Completa tutta la tripla raw3 Q interna nel residuo p7 F2 split h_out=1

C804 riduce a h=x₀=e₁, k=y₀=e₂* incrociati e Z=span(P,R0) triangolare superiore. Le due P-only annullano h,k in **tutte tre** le gambe, e le tre Q-active annullano Z sulle due gambe a,b. Pongo a=β_Q(k,·)=x* puro X, b=β_Q(·,h)=y* puro Y, e `α_i=a_i(h), β_i=b_i(k)` sui tre slot Q-active. Le cinque sono P-attive; normalizzo g_i(P)=1.

Dagli ordini con un argomento h e z∈Z, poi k e z∈Z, si ha
`Σ α_i g_i(z) b_i=b·z₁₁, Σ β_i g_i(z) a_i=a·z₂₂`.
A z=P ciò dice `b=Σα_i b_i,a=Σβ_i a_i`. Le famiglie a_i,b_i Q-active sono indipendenti, dunque se α_i≠0, g_i|Z=z₁₁; se β_i≠0, g_i|Z=z₂₂. Poiché z₁₁,z₂₂ indipendenti sul Z, **i supporti α,β sono disgiunti**. Per T(h,h,z)=0 e T(k,k,z)=0, il raw Q polarizzato in h,h deve appartenere allo span dei b_i con α_i≠0, e quello k,k allo span degli a_i con β_i≠0. Basta mostrare che questi due covettori raw proporzionali hanno **entrambe** le componenti lungo a e b nonzero. Costringono allora ciascun supporto ad avere almeno due slot, impossibili disgiunti in tre.

## Calcolo raw esatto
W_Q=span(a,b,c) e a,b annullano entrambi h,k perché kh=0 e sono covarianti esterne sui blocchi opposti. Quindi h,k hanno valutazioni raw proporzionali lungo una stessa direzione w₀, entrambe nonzero da H_Q(k,·)=a, H_Q(·,h)=b. Queste due covarianti sono indipendenti, e `H_Q(w₀,w₀)=0`. La purezza fisica h³ e b_i(h)=0 dà anche cubica raw zero su w₀.

Usa Fourier nel raw, variabili m,u,v in cui il pairing H_Q/Γ è `C m⊗m+ω u⊗v+ω² v⊗u`, C=1+Γ/δ=1/δ≠0,1. La cubica raw /Γ è
`u³+v³−3muv+[1−(C−1)²]m³`.
Scrivi w₀=(M,U,V). L'isotropia H e la cubica danno `UV=C M²` e `U³+V³=C(C+1)M³`; M≠0 (altrimenti anche U,V zero). Quindi `{U³/M³,V³/M³}={C,C²}`. Il raw polarizzato con due w₀, diviso Γ, ha coefficienti
`(C(1−C)M², U²−M V, V²−M U)`
sulle forme (m,u,v). Perciò in Fourier esattamente **una** tra le ultime due componenti è zero; l'altra è nonzero, poiché C≠1 e M,U,V≠0. Il covettore annulla w₀ e dunque appartiene al piano delle due covarianti H_Q(w₀,·), H_Q(·,w₀) (che sono a e b a scala); ciascuna di esse da sola ha invece **entrambe** le Fourier nonzero. Quindi nessun coefficiente nella combinazione a,b può essere zero, come richiesto.

**Stato:** tutte le triplette+cubo piccole, incluse raw1/raw2 e raw3, sono ora escluse (C790,C792,C804,C805). Nell'intera firma p7 F2 split h_out=1, all-active, sette wedge vere, due eccezioni multi-traccia e un cubo, resta **soltanto** la binaria+cubo su Q con una covariante interna, h,k accoppiati e centro affine A≠0 (C801/C803). Nessuna conclusione rank22 globale.
