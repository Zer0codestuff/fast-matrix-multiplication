# C434 · z non orientato, blocchi disgiunti: escluso rango S₁=3 con pivot nonzero

Caso C433 con rank H₁=3. I blocchi delle cinque coppie ordinarie sono disgiunti `L₂=⟨b,e,z⟩, L₃=⟨d,f⟩, R₂=⟨a,f,z⟩, R₃=⟨c,e⟩`, e sui due lati la somma ha dim5, quindi a₀=z_{O₁} e b₀=z_{I₁} nonzero. Le rette K,L sono i rispettivi annullatori, in O₁ e I₁ come vettori; r,s i generatori. Metti M=β₁(·,s), B=β₁(r,·), c₀=β₁(r,s). Qui c₀≠0 e rank S₁=3. W ha base M,B,w, con w che annulla r,s e dunque w∈⟨a₀,b₀,e,f⟩: M(r)=B(s)=c₀, M(s)=B(r)=0. Il pivot dà
`S₁=k a₀⊗b₀ − h B⊗M − u B⊗w − v w⊗M − t w⊗w`,
dove k≠0 e l'ultimo blocco 2×2 (h,u,v,t) è invertibile, poiché H₁ ha rango 3. I supporti di S₁ sono quindi ⟨a₀,B,w⟩ e ⟨b₀,M,w⟩. Essi si scindono secondo i due blocchi; sia (j₂,j₃) il profilo dei ranghi, la stessa coppia su entrambe le gambe.

## Profili (3,0) e (1,2)

In (3,0), a₀∈L₂ implica z_{O₃}=0 e b₀∈R₂ implica z_{I₃}=0; quindi z interno ⟨a,b⟩, da cui B∥d non contenuto in L₂, assurdo. In (1,2), il supporto sinistro contiene tutto O₃. Avere simultaneamente a₀ (uscente 1) e B nonzero con componente b (uscente 2) darebbe almeno due dimensioni modulo O₃, dunque B∥d, a₀∥a. Dualmente M∥c, b₀∥b. Affinché ⟨a,d,w⟩ contenga O₃, serve w∈⟨a,d,f⟩; dualmente w∈⟨b,c,e⟩. Questi due spazi sono disgiunti: impossibile.

## Profilo (2,1): almeno z_a o z_b nonzero

La riga di blocco 3 è comune alle proiezioni di a₀, B, w. La prima è −z_{O₃}, la seconda è B_d d. Se z_a≠0 allora B_d≠0 (il generatore r è annullato da a₀), quindi z_f=0 e w_f=0: il blocco 3 è la pura d. Dualmente z_b≠0 implica z_e=w_e=0. Per utilizzare questo fatto basta un solo arco assente. Se z_b≠0, usa E23, che non è visto dai nonordinari perché z_e=w_e=0 e M,B stanno nella stella 1. Sulla stella 1, con righe quozientate per ⟨a,b,z*⟩ e colonne per ⟨d⟩, la vera slice d⊗a non si può ottenere: S₂ contribuisce zero, β₃ solo multipli di d⊗c prima del quoziente (vale il ragionamento orientato C412, che richiede qui soltanto z_e=0). Serve solo d non in ⟨a,b,z*⟩. Se z_a=0, a₀=c e ciò è automatico. Se z_a e z_b sono entrambi nonzero, mancano anche z_f,w_f; o d non è in quel span oppure z_c=0,z_d≠0, nel qual caso si usa la slice duale E32, con c non in ⟨a,b,z*⟩. Se z_b=0,z_a≠0 vale direttamente il duale (c non in ⟨a,b,z*⟩ perché b₀=d). Il duale qui è trasponi e scambia i ruoli delle gambe traceless; non richiede scambiare i nodi.

## Profilo (2,1): z_a=z_b=0

a₀∥c,b₀∥d, B∥b,M∥a. Poni X=z_c c+z_e e, Y=z_d d+z_f f, con z_c,z_d nonzero. Le proiezioni nel blocco 3 di a₀, b₀ sono −Y/z_c, −X/z_d; i blocchi di rango1 impongono che la parte O₃ di w sia proporzionale a Y e la parte I₃ a X. Quindi w=pX+qY e z=X+Y. Scomposizioni nei blocchi: (w_L₂,w_L₃)=(p z,(q−p)Y), (w_R₂,w_R₃)=(q z,(p−q)X); inoltre (c_L₂,c_L₃)=((z−z_e e)/z_c,−Y/z_c) e (d_R₂,d_R₃)=((z−z_f f)/z_d,−X/z_d). Il blocco 2×3 di S₁ deve essere zero, ma il coefficiente sulla direzione e in base (b,e,z) si può ottenere soltanto da k c⊗d, ed è k' z_e e⊗X con k'≠0. Quindi z_e=0; dal blocco 3×2, z_f=0. Allora anche w_e=w_f=0, e la slice E23 qua sopra è impossibile, poiché z_c≠0.

Resta il pivot zero, o rank S₁≤2, oltre alla condivisione S₂/β₃. Non si presume che rank H₁=3 imponga rank S₁=3.
