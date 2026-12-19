# C430 · Chiusura del cluster di tre cubi su un nodo diverso dalla tripla eccezione

C420–C421 trattano p6+4, F split, cinque contributi centrali nonzero su tre nodi, con l'eccezione tripla singleton su P₁, tre cubi su P₂ e un singolo su P₃. Rimaneva il caso in cui alcuni pesi dei tre cubi si cancellano e almeno uno dei kernel K,L delle cinque ordinarie annulla le tre deviazioni della tripla. Le due famiglie ordinarie sono già indipendenti in questo caso (C420), e ciascuna delle cinque ordinarie ha coefficiente centrale nonzero quando interroga I (esattamente una traccia attiva).

Supponi per dualità (r∈Ksetminus0) e tutte le deviazioni della tripla si annullano su r. Quindi (H₁(r,·)=H₁(·,r)=0), mentre H₂ del nodo dei cubi è una matrice **simmetrica** su D. La slice ordinaria in I è la matrice
`S_I=eta_I-H₁-H₂`.
Poiché r∈K, (S_I(r,·)=0); ma β_I è il pairing simmetrico della traccia, H₂ è simmetrico e i due lati di H₁ su r sono nulli. Dunque anche (S_I(·,r)=0). Scrivendo S_I sulle cinque coppie ordinarie, l'indipendenza delle cinque forme sinistre e il fatto che i cinque coefficienti in I sono nonzero impongono che tutte le forme destre si annullino in r. Cioè **r è anche in L**.

Ora dalle slice 1/3, (β₁(r,·)=β₃(r,·)=0), così r è nella compressione uscente di 2. Di conseguenza (β₂(r,·)
e0) ma (β₂(·,r)=0) (r non ha archi entranti di 2). L'appartenenza a K,L impone però (β₂(r,·)=H₂(r,·)=H₂(·,r)=β₂(·,r)), contraddizione. Il duale tratta r∈L.

Così la cancellazione dei pesi non lascia alcun altro caso, e C420–C421+C430 chiudono tutta la configurazione con tre cubi sul nodo diverso dalla tripla eccezione. **Idea riusabile:** l'annullamento della parte antisimmetrica su un kernel rende comuni i due kernel della slice I; l'attività di ogni ordinaria rende quei kernel esattamente K,L, non solo contenenti K,L.
