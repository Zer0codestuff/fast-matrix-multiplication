# C-FMM-298 · Forme normali per i due rami complessi rimasti in C187
 
Continuazione di C295, non ancora un'esclusione complessa completa. L'eccezione deve comunque corrispondere al proiettore P di rango2. Per la parte con μ₁=μ₂=0, g=1/(3γ) è già escluso anche su ℂ dagli stessi C293/C294: i due covettori centrali hanno norme-traccia nonzero e ortogonali, perciò la medesima normalizzazione per coniugazione vale sui complessi.
 
## μ₁=μ₂=0 e g=0 su ℂ
Con F_R=2u_R+v_R, la traccia dà `tr(F_R²)=−3/2` e `tr(F_R u_R)=0`, `tr(u_R²)=0`. A differenza del reale, u_R non è necessariamente nullo. Coniuga F_R a diag(√−3/2,−√−3/2); u_R è fuori diagonale, con prodotto dei suoi due elementi zero. I tre tipi possibili, dopo riscalatura diagonale, sono quindi 0, E12 o E21. Il covettore ℓ su X è variabile nella carta (1,e) più (0,1). Il codice C297 in corso usa il rilassamento delle due orbite Q e cerca la medesima ostruzione di commutazione.
 
## Esattamente una μ nonzero su ℂ
Scrivi μ=μ₂≠0, μ₁=0 (scambia le due coppie Q se occorre). La caduta 6→4 della matrice `A=β_P−μ y₂⊗x₂` tramite H di rango2 è saturata. C218/C219 mostrano che il piano U delle deviazioni è confinato a W*=R*+X₂*+Y₂*, che A è invertibile su W, e che A−H è di rango3 lì. Scrivi H=L N Lᵀ, dove L=(u,v) ha due colonne covettori e `N=γ[[-1,1],[-2,-1]]`. Allora `Lᵀ A⁻¹ L=N⁻¹`: la riduzione massima di due ranghi equivale ad avere l'identità sul sottospazio di immagine dell'aggiornamento. I kernel ristretti sinistro e destro sono `A⁻ᵀL h` e `A⁻¹L h`, h∈ℂ². Le valutazioni delle deviazioni sui due kernel danno, a fattore scalare comune e permutazione ciclica, le stesse tre rette
`f=(-1,-1), g₂=(2,-1), g₃=(-1,2)`
come funzionali di h. La cubica sul kernel è x₂y₂ volte una forma lineare, uguale al prodotto di queste tre rette distinte. Dunque le righe `a=(u(X₂),v(X₂))` e `b=(u(Y₂),v(Y₂))` sono due di queste tre, proporzionate e distinte. Ruota u,v,w e normalizza X₂ per ottenere a=f, b=κg, g=g₂ o g₃. La parte alternante dell'identità di saturazione dà `(1+1/μ) det(a,b)=1/γ`, dunque μ≠−1 e `κ=μ/[γ(μ+1) det(f,g)]`.
 
Sia R(h) la parte 2×2 traceless dei due kernel, la stessa per sinistra e destra. Polarizzare la cubica lungo Y₁ per il kernel sinistro, e lungo X₁ per il destro, impone che R₁₂(h) sia multiplo di a(h), e R₂₁(h) multiplo di b(h). Scrivi quindi
`R(h)=[[c₁ f(h)+c₂ g(h), d f(h)], [e g(h), −c₁ f(h)−c₂ g(h)]]`.
La parte simmetrica rimanente fornisce `Gram = (f,g)^(-T) [N⁻¹ + aᵀb/μ − bᵀa] (f,g)^(-1)` sulle coordinate f,g. Le diagonali sono entrambe −1/6, dunque c₁,c₂∈{√−3/6,−√−3/6}; il prodotto de è l'entrata mista di Gram meno 2c₁c₂. Per g₂ l'entrata mista è (1−2μ)/(6(μ+1)); per g₃ è (μ−2)/(6(μ+1)). Se de≠0, la coniugazione diagonale non usata normalizza d=1. Se de=0, bastano le tre possibilità d=1,e=0; d=0,e=1; d=e=0. I soli parametri speciali de=0 sono μ=2 nel caso g₂ con segni concordi e μ=1/2 nel caso g₃ con segni concordi.
 
Questo riduce il sottoramo complesso μ nonzero a otto famiglie esplicite a un parametro più i valori speciali; C296 esplora il rilassamento lineare e l'ostruzione di commutazione per esse. Nessuna conclusione per altri 7+1 o rank22.
