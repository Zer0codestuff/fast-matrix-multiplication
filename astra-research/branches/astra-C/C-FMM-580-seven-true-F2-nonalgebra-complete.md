# C580 · Chiuso l'intero p7 F2 nonalgebra con due eccezioni e un cubo, sopra C

**Teorema di sottoramo:** non esiste formula ciclica esterna di MM3 con sette wedge veri e tutti attivi, due eccezioni multi-traccia, un cubo e F di dimensione2 nonalgebra. I tipi Jordan sono chiusi in C502/C568, binarie nel diagonale in C501, e gli altri rami diagonali in C576–C579. Qui chiudo l'ultimo punto misto C579. Questo **non** è un lower bound globale di rank22.

## Coordinate dell'ultimo punto e supporti dei due kernel

Normalizzazione C579: z=−1, `d=(−1,−ω²,−ω)`, `a=(0,1+2ω,−1−2ω)`, e `Γ₁=Γ₂=−3`. Gli orientamenti sono ε₁=ω, ε₂=ω²; il nodo diagonale J e un autovalore di ciascuno dei due blocchi condividono −1. I secondi autovalori sono −ω nel blocco X×Y, −ω² nel blocco Y×X. Scrivi r∈K_X e s∈K_Y i generatori sui tre archi di ciascun ciclo, numerati in ordine crescente sull'X e nel corrispondente ordine di archi **reciproci** su Y. Poni r′=Ad(f₁)r e s′=Ad(f₁)s. Dalle tre condizioni dei momenti `T₁/T₀=1+ω`, `T₂/T₀=ω` e dalla Vandermonde sui d_p si ha

`(r_p s_p f₁(a_{p+1}))_p ∥ (0,1,0)`.

In particolare r₁s₁≠0, e sugli altri due posti i prodotti sono zero. Se r o s fosse puro (solo indice1), sarebbe nel doppio kernel K∩L e avrebbe quadrato zero. La cubica derivata al punto puro, per tutte le y dello stesso ciclo, annullerebbe `∑Γ_i U_i(r)^2 U_i(y)` (o duale con s), poiché le ordinarie muoiono nei due slot ripetuti. Le due covarianti centrate del ciclo sono proporzionali ai due accoppiamenti del **vettore dell'altro ciclo** con f₁,f₂. Se quell'altro vettore è misto, queste due covarianti non sono proporzionali, perché i tre rapporti d_p sono distinti; e i due pesi in derivata sono nonzero. Contraddizione. Se entrambi puri, è il piano reciproco di C569. Dunque sono entrambi misti, ed esattamente supportati su due archi l'uno con intersezione nel solo indice1. Normalizza r₁=s₁=1. Ci sono i due casi A `(r,s)=((R,1,0),(0,1,U))` e B `((0,1,S),(T,1,0))`, con parametri tutti nonzero.

## La derivata della cubica deve essere sul nodo condiviso

Chiama U_i la forma Fourier sul ciclo X, V_i quella sul ciclo Y, per ciascuna eccezione i (per un orientamento può essere scambiata la denominazione rispetto alle Fourier astratte). H_i cross ha coefficienti 2 radici cubiche opposte moltiplicate per Γ_i. Normalizzando le coppie ordinarie con S_{f₁}, ciascuna appartiene a un unico nodo. Su X³, o su Y³, le sole coppie che possono usare **entrambe** le proprie gambe sul ciclo sono quelle al nodo comune −1. Sul ciclo la loro famiglia di sinistre ha una **singola** direzione a_X o a_Y (il blocco J vive all'esterno), e le destre analogamente b_X,b_Y.

Pertanto con r ripetuto e un terzo argomento x∈X, il residuo della derivata cubica
`tr(r²x)−∑Γ_i U_i(r)^2U_i(x)`
deve essere proporzionale ad a_X: r è nel kernel sinistro, rimane solo il contributo g(r)·a(x)·b(r). Vale analogamente su s con a_Y e, usando r′ o s′ nel kernel destro, rispettivamente b_X,b_Y. Notare che le vere cubiche di r,s,r′,s′ sono tutte zero (esattamente due archi del 3-ciclo), e la cubica centrata cancella su ciascuno per le ordinarie che muoiono sul kernel.

## Caso A: due coefficienti obbligati, ma il loro prodotto è quattro volte minore

Sia X_j (resp. Y_j) la matrice della slice f_j sul rettangolo X×Y (resp. Y×X). Dal replay esatto C580, la retta immagine di `X₂+ωX₁` contiene un vettore nonzero nella coordinata 0 (è a_X), e quella di `Y₂+ω²Y₁` nella coordinata 2 (a_Y). Le forme U_i su X sono appoggiate nel supporto di s, indici 1,2; le forme V_i su Y nel supporto di r, indici 0,1. Le derivazioni centrate in r e s annullano rispettivamente r,s, perciò il residuo su X è supportato soltanto in indice2 (vero tr(r²x) coefficiente R), e su Y soltanto in indice0 (vero coefficiente U). Le rette a_X,a_Y non sono queste. Quindi **entrambi i residui sono zero**: i quadrati Fourier derivati devono fornire coefficienti rispettivamente R e U.

Calcola invece il prodotto di quei due coefficienti. Dalle cubiche su r,s i contributi degli i=1,2 al cubo attivo sono opposti. Il coefficiente centrato al posto mancante è quindi il peso `Γ₁U₁(r)^3` (o `Γ₁V₁(s)^3`) moltiplicato per la differenza dei rapporti della forma tra il posto mancante e il posto comune1. Il prodotto dei pesi vale `H₁(r,s)^3/Γ₁=1/3`, perché `H₁(r,s)=f₁(a₁)/2=1+ω`. Le differenze dei rapporti sono

- per X dal supporto `f_i s′` nel pairing: `−(1−ω²)U/(2ω)`;
- per Y da `f_i r`: `(1−ω)R/[2(1+ω)]`.

Il prodotto totale è `RU/4`, non RU. Contraddizione.

## Caso B: il duale usa i sollevamenti veri del kernel destro

Prendi le derivazioni **su r′,s′**. Il replay C580 dà che la retta riga di `Y₂+ω²Y₁` (b_X) ha coefficiente nonzero in indice2, e la retta riga di `X₂+ωX₁` (b_Y) ha coefficiente nonzero in indice0. Ma i residui per r′ e s′ sono appoggiati rispettivamente soltanto sull'indice0 e sull'indice2 (stesso argomento dei supporti e cubiche zero), dunque si annullano entrambi. Il prodotto dei coefficienti richiesti della traccia è `r′₁r′₂ s′₀s′₁=4ST` (r′ viene riscalato da `f₁(a_p)/f₁(a_{p+1})` e s′ dall'inverso).

Per il prodotto dei coefficienti centrati, il fattore dei cubi è ancora `H₁(r′,s′)^3/Γ₁=1/3` (accoppiamento vero invariato per Ad f₁). Le differenze dei rapporti al posto mancante sono ora `(1−ω) f₁(a₁)T/f₁(a₂)` per X, e `(1−ω²) f₁(a₂)S/f₁(a₁)` per Y. Il prodotto totale è ST, non 4ST. Contraddizione.

Entrambi i calcoli e le quattro rette da matrici rank-one sono ricostruiti indipendentemente da `fmm_p7_diagonal_cycle_final_audit.py` in Q[ω], con il confermato `T/T₀=(0,1,0)` da Vandermonde. Restano separati i profili con F un'algebra (incluse ripetizioni del nodo grande con W dim4), altre quantità di eccezioni, o wedge non attivi. Non estrapolare a tutte le formule rank22.
