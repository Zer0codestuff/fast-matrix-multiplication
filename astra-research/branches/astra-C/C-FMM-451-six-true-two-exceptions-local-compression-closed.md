# C451 · Due eccezioni: escluso anche il locale a compressione quadrato-zero

Resta da C450 il tipo F=⟨I,E12,E13⟩, R=rad F quadrato-zero (il trasposto è equivalente). Per C449 le due binarie hanno l'uscita sulla stessa retta s∈kerρ∩R; entrambi gli output sono nonzero perché Is=s. Le loro gambe inattive sono precisamente questi output a scala. Coniuga nel blocco 2×2 per prendere s=E12, senza cambiare F. Sul sottospazio `H=s^⊥={X:X₂₁=0}` di dimensione8, le due binarie **si annullano interamente**, non solo le loro slice centrali.

Siano a_i,b_i le due gambe traceless di ciascuna delle quattro ordinarie, e g_i quella attiva. Le a_i,b_i annullano F. Da C450 su D/R esse formano due basi, e ciascun g_i(I)≠0. La parte alternante vera è Cartan `ω(x,y,z)=tr([x,y]z)`, a scala. Su H si ottiene soltanto l'alternazione delle quattro ordinarie (nessun contributo dai cubi), cioè `∑ g_i∧a_i∧b_i`. Contraendo con I∈H, la somma dei quattro bivettori `g_i(I) a_i∧b_i` è zero. Come C100/C176, lo span W delle gambe a_i,b_i ristrette ad H ha dimensione ≤4: le otto colonne con pairing simplettico nondegenere (tutti coefficienti nonzero) generano una riga isotropa. D'altra parte le gambe a_i hanno quattro restrizioni indipendenti a D/R, quindi dim W=4.

Metti K=ann_H W. K ha dimensione4, contiene F, e K∩D=R perché le a_i generano tutto (D/R)*. Segue K∩(F+D)=F. Ma ω|H si annulla con due argomenti in K, essendo ogni wedge composto da due gambe in W. Per ogni f∈F e k∈K si ha dunque `[f,k]∈H^⊥=⟨E12⟩`.

Scegli k∈K\F. Poiché k∈H, k₂₁=0. La voce (3,2) di `[E12,k]` è −k₃₁, che deve essere zero. Quindi k ha prime coordinate di colonna k₂₁=k₃₁=0 e appartiene a F+D: infatti D è lo spazio di tali matrici a traccia zero, e I appartiene a F. Ciò contraddice K∩(F+D)=F. Nessuna ipotesi su una normale del tensore 2×2 residuo è necessaria.

**Conclusione:** C449/C450/C451 escludono *entrambi* i tipi locali di F nel ramo p6+≤4, sei wedge veri tutti attivi, esattamente due eccezioni, siano esse binarie o triple. Per e2 restano F diagonale e F duali×campo; altri profili non inclusi.
