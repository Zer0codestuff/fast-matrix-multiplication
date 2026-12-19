# C-FMM-342 · p6+≤3, una eccezione tripla e un cubo centrale nullo: esclusione su ℂ

C339 riduce p6+≤3 con sei wedge veri/attivi e una sola eccezione tripla a F diagonale. Supponi che uno dei cubi si annulli su F. Servono esattamente due altri cubi e la tripla eccezione, con tre forme centrali indipendenti (slice I di rango3 su F). Come in C339, le loro uscite devono stare in F e, scegliendo direzioni duali, sono coordinate di Fermat. Normalizza l'eccezione sul vertice 1 e i due cubi su 2/3. Rimane il cubo traceless w³, supportato su D. Le deviazioni centrate d dell'eccezione generano un piano U⊂D*, e l'aggiornamento H sulla sola slice 1 ha entrambi i supporti uguali a U e rango2.

## Cinque coppie ordinarie indipendenti
Nel kernel sinistro K delle cinque gambe ordinarie, le slice 2/3 costringono r nella compressione uscente dal vertice1. Perciò β₁(r,r)=0, e H(r,r)=0 equivale alla somma dei quadrati delle deviazioni zero. La mappa d|K è iniettiva dal pairing traccia (se d(r)=0, tutte le β_i(r,·)=0). Sul piano delle tre deviazioni a somma zero, la forma somma-dei-quadrati è nondegenere, quindi un sottospazio totalmente isotropo ha dimensione≤1 anche su ℂ. Dunque K è una retta e la dimostrazione duale dà anche L una retta. Inoltre ogni loro generatore r/s ha w(r/s)≠0: le tre deviazioni di un generatore sono una tripletta nonzero con somma e somma di quadrati nulle, dunque prodotto nonzero; nella valutazione cubica della formula le ordinarie e i cubi diagonali spariscono e tr(r³)=tr(s³)=0. (L'ultimo fatto vale sulle compressioni entrante e uscente.)

Le cinque coppie indipendenti danno due disgiunte per β₂,β₃. Chiama Q₂,Q₃ i loro contributi nella slice 1, e R₁ il contributo rank1 della quinta (attiva solamente su 1). Come in C331, il confronto
`A=β₁−Q₂−Q₃=H+R₁`
impone rank(Q₂)+rank(Q₃)≤1 (tre blocchi disgiunti sulle righe e sulle colonne di A).

## Classificazione delle slice
Se Q₂=Q₃=0, la disuguaglianza di rango
`1=rank(β₁−H)≥d_L+d_R`
usa d_L=dim della proiezione di U fuori O₁, d_R=dim proiettata fuori I₁ (Sylvester sul fattore intermedio delle due matrici di rango2). Ma O₁∩I₁=0 implica d_L+d_R≥dim U=2. Impossibile.

Scambia 2 e 3 per avere Q₂ rank1. Dalla saturazione rank A=3 e dai supporti di A, il supporto U di H su entrambe le gambe è contenuto nell'intersezione ((O₁+langle l₂angle)cap(I₁+langle r₂angle)), che è a sua volta in span delle coordinate 12,21. Perciò U è esattamente quel piano, l₂ è puro21, r₂ puro12. La coppia di β₂ che contribuisce su 1 è 21⊗12; l'altra è allora 23⊗32 (l'unica sottrazione della prima che lascia rango1). A ha una parte noninterna 13⊗31 e per il resto è interna. Quindi R₁ deve essere esattamente 13⊗31, perché H è puramente interna e il residuo non può avere rango1 se resta una parte interna nonzero disgiunta. Le due coppie di β₃ sono supportate da Y×X con X=span(13,23), Y=span(31,32), qui in coordinate covettoriali. I generatori K,L sono E12,E21 rispettivamente: H(r,·)=β₁(r,·) e H(·,s)=β₁(·,s) possono avere supporto soltanto interno. In particolare w(E12) e w(E21) sono nonzero.

## Due slice incompatibili per un solo cubo
Fissa il primo argomento f=E12 oppure E21 e restringi gli altri due all'esterno (W=langle E13,E23,E31,E32angle). L'eccezione muore (deviazioni interne a U, ed è tutto D), come i due cubi diagonali e la coppia 21⊗12 (richiede due archi interni). Le altre coppie hanno entrambe le gambe traceless esterne, quindi possono dare solo la loro matrice moltiplicata dalla forma centrale in f. Nella proiezione delle matrici su X×Y, il loro contributo è soltanto diagonale, da 13⊗31 e 23⊗32. Il cubo traceless dà (w(f) w_X⊗w_Y), lo stesso vettore a scala nel quoziente modulo queste due matrici diagonali. Le vere due slice, invece, sono 23⊗31 e 13⊗32, quindi linearmente indipendenti nel quoziente. Contraddizione.

Rimangono in C339 soltanto i nodi centrali ripetuti (tutti e quattro i contributi nonzero) con uscite fuori F. Non è stato trattato p6+4.
