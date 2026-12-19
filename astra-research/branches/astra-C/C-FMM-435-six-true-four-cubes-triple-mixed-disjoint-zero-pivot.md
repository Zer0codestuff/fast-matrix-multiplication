# C435 · z non orientato, blocchi disgiunti: escluso anche il pivot zero

Notazione C434, ora c₀=0 e rank H₁=3. M e B sono proporzionali rispettivamente ad a₀=z_{O₁} e b₀=z_{I₁}: ciascuno appartiene alla retta di O₁ / I₁ che annulla il rispettivo kernel r/s. Entrambi annullano r,s, quindi scrivi W=⟨M,B,w⟩ con w(r),w(s) entrambi nonzero (altrimenti l'equazione H₁(r,·)=B o quella duale fallirebbe). Siano α=1/w(r), β=1/w(s). Le due valutazioni di H₁ impongono
`H₁=α w⊗B+β M⊗w + A M⊗M + J M⊗B + C B⊗M + D B⊗B`,
con C≠0 per rank H₁=3: nella matrice con righe (w,M,B), colonne (B,w,M), il determinante è αβC. Scegli A₀∈O₁ e B₀∈I₁ con A₀(r)=B₀(s)=1. Si ha β₁=A₀⊗B+M⊗B₀+θ M⊗B (sottratti i primi due termini, devono annullarsi le valutazioni a r e s). Quindi S₁ ha la forma
`(A₀−αw)⊗B + M⊗(B₀−βw) − A M⊗M + (θ−J)M⊗B − C B⊗M − D B⊗B`.
Poiché A₀−αw non annulla s e B₀−βw non annulla r, entrambe le tre famiglie di fattori sono indipendenti. Dato C≠0, la matrice centrale è invertibile: **rank S₁=3**. I due supporti contengono entrambi M,B. Inoltre c₀=0 equivale a z_a z_b+z_c z_d=0: r,s sono rispettivamente sulle rette di coordinate (−z_c,z_a) e (−z_d,z_b), con il pairing β₁ usuale.

## Profili dei blocchi

- **(3,0).** M∈L₂ implica z_{O₃}=0, e B∈R₂ implica z_{I₃}=0. Allora z∈⟨a,b⟩ con z_a z_b≠0, incompatibile col pivot zero.
- **(1,2).** La proiezione sinistra di M nel blocco 2 ha parte nonzero O₁; quella di B, essendo B∈I₁, è pura b se nonzero. Devono quindi avere B_b=0. Dualmente M_a=0. Questo dà z_a=z_b=0 e z_c z_d≠0, nuovamente pivot nonzero.
- **(2,1).** La proiezione sinistra blocco 3 di M è proporzionale a z_{O₃} e quella di B è B_d d. Se z_d≠0, la seconda è nonzero, quindi z_f=0, e anche w_f=0 dalla proiezione di A₀−αw. Dualmente se z_c≠0, si ha z_e=w_e=0. Almeno una tra z_c,z_d nonzero per il pivot zero. Se z_c≠0, la slice E23 proposta da C434/C412 ha i nonordinari nulli e d non in ⟨a,b,z*⟩ poiché z_c≠0. Se z_d≠0, usa il duale E32. Contraddizione.

Insieme a C434, un eventuale profilo disgiunto con H₁ rank3 deve avere **pivot c₀≠0 e rank S₁=2** (non rank≤1: Sylvester sui supporti comuni W rispetto ai disgiunti O₁,I₁ dà rank S₁≥2). Rimane inoltre il ramo di condivisione.
