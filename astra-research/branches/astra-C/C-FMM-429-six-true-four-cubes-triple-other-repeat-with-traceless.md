# C429 · p6+4 con una tripla eccezione e un cubo completamente traceless: chiusura

C347 e C428 lasciano, con un cubo traceless z³, solo: F split e tre cubi centrali, uno puro sul nodo 3 e due sul nodo 2 distinto dalla tripla eccezione pura su 1. Sulle slice diagonali di D le modifiche sono (H₁) ciclico centrato di rango2 con supporti comuni U, (H₂=kappa w²) (rank1, da due cubi sul nodo 2), H₃=0. Sul D³ ci sono la tripla centrata, un multiplo di w³, e z³. Assume w≠0 (altrimenti C347).

## Coppie indipendenti
I due kernel K,L non possono vedere w simultaneamente (forzerebbero (w∈I₂∩O₂)). Per dualità w|K=0: r∈K sta in O₁ compressione uscente e, dal fatto che H₁(r,r)=0, le deviazioni d(r) occupano un sottospazio isotropo del piano a somma zero. La mappa d|K è iniettiva dal pairing traccia, quindi dim K=1. Se w|L=0, vale il duale. Altrimenti w∈O₂ e s∈L ha solo coordinate 12,21,31,32, con s₁₂,s₃₂ proporzionali a s₂₁, come in C385. La mappa β₁(·,s) è iniettiva, e se dim L=2 la sua immagine è tutta O₁. Quindi U=O₁, ma O₁ valutata su L dà al più una retta (13 assente); ciò contraddice l'iniettività di d|L. Pertanto dim L=1 anche qui. S₁=β₁−H₁ ha rango≤2 come C395 (β₁ ha valutazioni nonzero sui due kernel).

Poni a,b,c,d,e,f=12,21,13,31,23,32 per i covettori; X=span(c,e), Y=span(d,f). Le due vere slice E12,E21 sugli ultimi due argomenti esterni, in X×Y modulo la diagonale c⊗d,e⊗f, sono e⊗d e c⊗f.

## w fuori O₂,I₂
I due kernel annullano w, e r∈O₁,s∈I₁. Poni (L=β₁(r,·)in I₁), (M=β₁(·,s)in O₁). Sono nonzero e generano U. Poiché (L(r)=M(s)=0), il pivot (c₀=β₁(r,s)) deve essere nonzero (altrimenti le due forme di U annullano r). Nei supporti di H₁, le condizioni di valutazione e le due quadratiche nulle sui kernel danno
`H₁=M⊗L/c₀+h L⊗M`
con h≠0 (C333). Dunque S₁ rank2 è somma della rank1 pivotata di β₁ con supporti (O₁'	imes I₁') (forme che annullano r,s) e di un multiplo di (L⊗M). Il gruppo S₂ rank3 ha supporti (O₂+w,I₂+w) e β₃ rank2 O₃×I₃.

### Gruppi disgiunti 3+2
S₁ deve usare una coppia di ciascun gruppo. Infatti, se entrambe appartenessero a S₂, le sue gambe L e M, pure in I₁/O₁, esigerebbero (L∈O₂,M∈I₂) (la proiezione di w su O₁ e I₁ è nonzero, altrimenti i 3+2 supporti non sarebbero indipendenti). Ne segue L pura b,M pura a, r=E12,s=E21, e (O₁'=langle cangle,I₁'=langle dangle). Per avere (c∈O₂+w) occorre che w non abbia componente O₃, contraddicendo il suo componente in d (da (I₁') e w(s)=0). Se entrambe da β₃, O₁' non può appartenere a O₃.

La coppia di S₁ che appartiene a β₃ deve avere gambe L pura d,M pura c (O₁' non ha componenti O₃ e I₁' non ha componenti I₃). Dunque r=E13,s=E31, e la rimanente coppia di S₁ è a⊗b. Avere a∈O₂+w,b∈I₂+w forza w interno span(a,b). Allora le coppie di S₂ hanno parti esterne esclusivamente riga e, colonna f; se il primo argomento E12/E21 occupa una loro gamba traceless l'altra finisce dal lato opposto (X in colonna o Y in riga) e muore in X×Y. Le loro contribuzioni sono quindi solo diagonali, e le coppie di β₃ orientate al contrario. La tripla eccezione sostenuta su U=span(c,d) dà solo diagonale nel blocco, w³ muore. Un solo z³ non dà le due direzioni incrociate indipendenti.

### Gruppi con una condivisione
Da C385, (w∈langle e,fangle) con entrambe le componenti. La condivisa è f⊗e, l'altra di β₃ è d⊗c. Dopo sottrarre la condivisa da S₂, restano due coppie di una matrice (b⊗a+L_o⊗R_o), con L_o,R_o esterne in ⟨e,f⟩. Le loro due gambe esterne su e,f sono nonzero separatamente: il residuo esterno rank1 ha le due voci diagonali nonzero. La quinta coppia R₁ (solo nodo 1) obbliga S₁ a usare anche esattamente una delle altre.

La condivisa f⊗e non è possibile (S₁ è sostenuta nella stella 1). Se si riusa una delle due di S₂', deve essere b⊗a (uniche direzioni nelle rispettive gambe e nella stella). Ne seguono L pura b,M pura a e R₁=c⊗d (la coppia pivotata), e U interno. L'altra coppia di S₂' è interamente esterna sulle due direzioni e/f, perciò per le slice E12/E21 dà soltanto una diagonale nella proiezione X×Y. Tutto il resto è nullo o diagonale, e z³ non basta.

Se si riusa d⊗c di β₃, allora L=d,M=c, R₁=a⊗b, U=span(c,d). Fissa il primo argomento E23, poi E32, e restringi gli altri due alla stella 1. Tripla e w³ muoiono, e la condivisa f⊗e richiede due archi fuori stella. R₁ e d⊗c danno a⊗b e d⊗c multipli. Le due coppie di S₂' hanno sinistra in span(b,e,f) e destra in span(a,e,f). Possono dare un multiplo b⊗a quando il primo argomento è nella forma centrale; se è in una gamba traceless, la loro contribuzione ha riga a o colonna b, per la gamba rimanente. Quindi, proiettando le righe modulo a e colonne modulo b, le ordinarie valgono solo nello span di b⊗a,d⊗c. La vera slice E23 dà d⊗a, forzando (z(E23)z(E31)z(E12)
e0). Nella stessa slice, la voce c⊗a è falsa e deve essere zero: quindi z(E13)=0. Ma la vera slice E32 dà b⊗c e richiederebbe z(E13)≠0. Contraddizione.

## w∈O₂ oppure I₂
Per dualità assumi O₂. S₂ rank2 ha supporti O₂ e il grafico di (I₂+⟨w⟩), disgiunto da β₃ a sinistra. S₁ usa al più una delle loro quattro coppie, oltre a R₁. Scrivi (A=β₁-q=H₁+R₁). Se q=0, i supporti comuni U dim2 e (O₁cap I₁=0) contraddicono Sylvester come C342. Se q viene da β₃, la saturazione impone U=span(c,d), q pura d⊗c e R₁=a⊗b. Se q viene da S₂, la saturazione impone (U⊂(O₁+l₂)cap(I₁+r₂)). Come C419, con (w=lambda b+mu e) e (r₂=x(a-kappalambda w)+y(f-kappamu w)), l'intersezione dim2 esige y=0, l₂ pura b e (lambdamu=0) (deve contenere le due forme a e l₂, le sole del supporto sinistro senza c). Allora U=span(a,b), R₁=c⊗d.

In entrambe le possibilità tutte le nonordinarie eccetto z³ proiettate nel blocco esterno X×Y sono diagonali o zero sulle due slice E12/E21: U interno o span(c,d), e w³ è sostenuto da O₂. Le coppie di β₃ e R₁ non danno incroci. Quelle di S₂, con riga O₂ e colonna (I₂+O₂), hanno proiezione diretta in X×Y sulla sola diagonale e⊗f. L'unico altro contributo può venire quando E21 occupa la gamba sinistra (che vede 21), e allora la gamba destra può entrare con la sua esterna X=e sulla riga. Dunque la sola possibile voce ulteriore è e⊗d nella slice E21, **opposta** al bersaglio c⊗f di tale slice. Per E12 il cubo z deve fornire e⊗d nonzero senza c⊗f; la stessa retta non può fornire c⊗f per E21. Contraddizione.

Con C347 e C428 ciò chiude F diagonale con una tripla eccezione e almeno un cubo completamente traceless, nel ramo sei veri tutti attivi p6+≤4.
