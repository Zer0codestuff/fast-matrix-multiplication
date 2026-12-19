# C-FMM-326 · Due eccezioni: riduzione dei nodi centrali e sottoramo split tridimensionale

Passo successivo dopo C325, non un'esclusione. Assumo p=7, tutti i wedge veri, e=2 orbite multi-traccia e c≤1. C319 impone m≥6. Se m=6, serve c=1 e dim F=3; resta un'orbita completamente traceless che può contribuire su F×F, ma non sulla slice con I. Il caso sotto riguarda m=7.

Se tutti sono attivi, F è abeliano: ogni wedge si annulla con due ingressi da F, perché almeno uno interroga le due forme traceless in D; la forma traccia nondegenere trasforma ciò in [F,F]=0. C319 dà 2≤dim F≤3. In F×F restano esattamente i due quadrati lineari delle eccezioni e (se presente) quello del cubo: una forma lineare λ_j normalizzata con λ_j(I)=1 per ciascuna direzione attiva; il contributo è `λ_j(f)λ_j(g)·S_j` con S_j corrispondente all'uscita effettiva.

## Dim F=3 (richiede c=1)
Le tre direzioni λ_j sono indipendenti, e dalla moltiplicazione con I i tre S_j sono in F e costituiscono una base. È quindi un'algebra commutativa unitaria con tre prodotti in dimensione3, perciò split: i tre usi effettivi corrispondono ai tre idempotenti ortogonali, tutti di rango1. Ciascuna eccezione deve avere tre gambe attive: se solo due sono attive, l'uscita effettiva S_j è il terzo fattore tracciato zero, incompatibile con un idempotente di rango1. A meno di coniugazione, F è l'intero diagonale, D è l'off-diagonale, il cubo è su Q=E33 e le eccezioni sui due proiettori E11,E22.

Sui reali, le cinque coppie ordinarie in D sono indipendenti in entrambe le gambe: il kernel comune sinistro (o destro) si annulla sulla slice Q non aggiornata; sul suo annullatore, la forma della traccia ha indice negativo 1 e radicale di dimensione2. Ogni vettore nonzero nel kernel comune è di norma traccia negativa, perché la somma dei due aggiornamenti simmetrici è negativa semidefinita, e uguaglianza zero implicherebbe che entrambi gli aggiornamenti annullano il vettore e che β_I lo annulla. Dunque la dimensione del kernel è 1. La slice Q di rango2 è sostenuta da due esatte coppie duali Y×X; restano tre ordinarie con coefficiente Q zero. Questa parametrizzazione completa sul reale, con due eccezioni normalizzate e variabili lineari eliminate, è implementata nel pilot C322 (nessuna formula verificata).

## Dim F=2
Scrivi F=span(I,A), A non scalare. Se su F agiscono soltanto due direzioni λ distinte, il sottotensore su F×F ha uscita nel suo span di dimensione2 per l'identità; dunque A²∈F e si ottiene ancora F split aggregando gli slot con la stessa direzione (due prodotti minimi). Questo include c=0, quando entrambe le eccezioni devono avere tre gambe attive; con c=1 e un duplicato, non si forza ogni uscita individuale a stare in F.

Se invece le tre direzioni sono distinte, c=1 e il prodotto F×F fornisce tre direzioni di uscita quando A²∉F. I nodi α_j=λ_j(A) esprimono le uscite effettive come **polinomi di Lagrange**
`S_j = Π_{i≠j}(A−α_i I) / Π_{i≠j}(α_j−α_i)`.
Infatti la moltiplicazione I², IA, A² determina tre equazioni di Vandermonde con colonne S_j. Per eccezione tripla o cubo, tr(S_j f)=tr(S_j)λ_j(f) per f∈F; per eccezione binaria l'uscita tracciata zero è in D, e vale la stessa relazione (entrambi i lati zero). Dunque
`tr Π_j (A−α_j I) = 0`.
Una eccezione a due tracce richiede inoltre tr(S_j)=0. Se A ha tre autovalori distinti, A,A²,I sono indipendenti e la forma traccia sul loro algebra diagonale è nondegenere. Siccome F ha dimensione2, al più una delle tre uscite S_j indipendenti può stare nell'annullatore di F in tale algebra; perciò **al più una eccezione binaria** nel caso generico. Queste sono condizioni necessarie a pochi parametri, da usare per la prossima classificazione; non costituiscono da sole una formula o un'esclusione.
