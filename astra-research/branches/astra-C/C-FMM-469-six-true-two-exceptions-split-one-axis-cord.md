# C469 · Difetto 1, corda eccezionale con un asse: due triple nonassi impossibili

Nel ramo p6+≤4, sei wedge veri attivi, F split, due eccezioni triple, h_out=1. Siano i loro nodi indipendenti λ,μ. Assumi che il loro piano contenga **esattamente un asse** x₃, e che nessuno dei due nodi sia quell'asse. Quindi x₃=a₁λ+a₂μ con entrambi a_i≠0, e l'annullatore f₀ del piano ha coordinate nonzero f₁,f₂ sui vertici 1,2, zero su 3. Gli aggiornamenti sono λ H₁+μ H₂+G w², ove H_i ciclico centrato rank2 di supporto comune U_i, e w è l'unica direzione esterna su D (le medie di tutte le triple e cubi giacciono in questa retta). Questa ipotesi non richiede alcuna conica, né prescrive G.

La slice f₀ ha forma `S_f₀ = β_f₀−G(f₀) w²`. Poni A=O₁+O₂ a sinistra, B=I₁+I₂ a destra, i supporti 4D di β_f₀. Se G(f₀)w²=0, la slice rank4 fissa il kernel ordinario sinistro O₃. Se la correzione è nonzero e w esce da entrambi A,B, rank S_f₀=5, assurdo. Quindi almeno un lato contiene w, supponi w∈A.

## Se rank S_f₀=4

Il supporto sinistro ordinario è A, quindi K=O₃. Su K, w(r)=0. Dalle equazioni su tutte le slice segue H_j(r,·)=a_j β₃(r,·), di immagine I₃ tutta dim2 e nonzero. Quindi U_j=I₃, e proprio perciò H_j(r,·)=0 su O₃, assurdo. Duale se w∈B. (Quando il correttivo era zero, se w∉A ma G(f₀)=0, usa direttamente che G sta nel piano λ,μ: assorbire la variance in H_j, i due blocchi quadrati nulli vietano il misto rank2 di almeno una H_j corretta, come C465.)

## Se rank S_f₀=3

Un abbassamento esige w∈A∩B, cioè interno `R=span(a=12,b=21)`, e G(f₀)≠0. Entrambe le coordinate di w sono nonzero, altrimenti sottrarre il quadrato puro da un blocco interno offdiagonale di rango2 non abbassa il rango (determinante immutato). Scrivi X=⟨13,23⟩,Y=⟨31,32⟩. Il supporto sinistro di S_f₀ contiene X tutto e una retta interna. Le gambe ordinarie hanno span ≤4, quindi il kernel sinistro K contiene almeno un r∈O₃ nonzero; dualmente L contiene s∈I₃ nonzero. Entrambi vedono w zero. Valutando tutte le slice, H_j(r,·)=a_j β₃(r,·)=a_j B₀ e H_j(·,s)=a_j β₃(·,s)=a_j M₀. Con B₀∈X nonzero, M₀∈Y nonzero, entrambe le H_j hanno **lo stesso** supporto comune `U=span(B₀,M₀)` contenuto nella stella 3. Nessun aggiornamento crea blocchi interni-esterni: quelli centrati sono solo esterni, e w² solo interno, così come le β_f sono a blocchi.

Lo span sinistro ordinario contiene X dim2, e una direzione con parte Y nonzero dalla slice S₃: β₃ ha immagine Y dim2, non annullabile interamente dalla parte proiettata di H_j che è nella sola retta M₀. Poiché viene da una colonna esterna di S₃, si può sceglierla senza parte interna. Restano quindi al più una dimensione pura R nello span sinistro; dualmente nelle destre. Per ogni f, il blocco interno `f₁ a⊗b+f₂ b⊗a−G(f)w²` è dunque in uno stesso spazio di matrici di dim≤1 (prodotto di due rette o zero). Allora lo spazio offdiagonale 2D span(a⊗b,b⊗a) deve essere contenuto nella somma di questa retta di matrici e ⟨w²⟩, quindi uguale a essa. Ma w² ha entrambi i termini diagonali nonzero. Contraddizione.

Questo esclude, in particolare, il caso equilibrato C466 p nonasse con entrambe le eccezioni (necessariamente triple, nonassi) sul componente che contiene un solo asse. Il componente con due assi e i casi con una binaria restano fuori dal teorema.
