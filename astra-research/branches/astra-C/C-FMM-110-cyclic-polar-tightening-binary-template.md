# C-FMM-110 · Template binario: esclusi tutti i casi a tre poli, e più casi a quattro poli

Nel settore rank22 ciclico con quattro orbite di taglia3 e dieci cubi, si chiudono: **tutti** i casi di esattamente tre termini polari (ogni ordine), tutti i casi con quattro poli dati da due coppie di cubi cancellabili separatamente, e tutti i casi con quattro poli dati da un'intera orbita noncubica più un cubo. Rimane in questo checkpoint soltanto il caso di quattro cubi polari che coalescono tutti sulla stessa direzione (C114 in corso) e cinque o più poli. Nessuna pretesa sul rango generale 22.

## Template e diagonale su F2

La classificazione C102 passa a F2: si può passare alla chiusura algebrica per i lemmi su Segre/centralizzatore, mentre le quattro rette kernel del template sono definite su F2 e i quattro coefficienti wedge nonzero valgono automaticamente uno. Nel trasporto della formula alla base nota si conserva tr(Y² Z) e tr(YZ): lo stabilizzatore Cartan è (sopra la chiusura algebrica) una coniugazione o trasposizione coniugata moltiplicata da una radice cubica dell'unità, per il sollevamento via Segre in C102. Se l'azione è definita su F2, la radice scalare è 1: la Frobenius lascia il tipo di automorfismo invariato e una trasformazione scalare che è anche automorfismo del bracket nonzero deve essere l'identità. Quindi si normalizzano i quattro spazi wedge alle quattro basi binarie del seme senza modificare queste mappe. Le sei permutazioni di una base si riducono a un'unica scelta per la mappa diagonale; gli ordini ciclicamente opposti sono riammessi separatamente per il controllo sul tensore completo.

Per una tripla u,v,w scriviamo O per la somma ciclica e Q(Y)=O(Y,Y,·). Ogni spazio wedge ha 28 basi non ordinate su F2, per 28^4=614.656 scelte. La differenza

    F(Y) = tr((Y²+Y) · ) + somma dei quattro Q(Y)

è lineare su F2, perché le polarizzazioni quadratiche dei quattro Q sommano alla forma Cartan. Verifiche esatte includono tutti i 36 accoppiamenti delle coordinate di base della polarizzazione. Si rappresentano le mappe come 81 bit tramite valutazione sulle nove coordinate. La tabella C108 contiene 36 mappe di rango1, 758 di rango2 e una di rango0; tutte le altre hanno rango superiore.

## Caso tre poli, e caso quattro cubi in due coppie cancellabili

Per C107, tre cubi polari possono lasciare soltanto il residuo in cui compaiono nove cubi trace-active e un'orbita tangente W(a,a,w) traceless oltre alle quattro orbite del template. I nove cubi devono essere una base ortonormale per B=tr(YZ), perché coprono l'intera slice centrale con rango9. La loro diagonale è B(Y,·). La diagonale di W(a,a,w) è a(Y)w; dunque F è di rango1. Ogni mappa di rango1 determina a,w univocamente over F2. Dopo aver sottratto le quattro orbite e la W, rimane un tensore simmetrico K. Se K fosse quella somma necessaria di nove cubi, il prodotto definito tramite B, B(x*y,z)=K(x,y,z), sarebbe isomorfo al prodotto per coordinate in F2^9, quindi **associativo**. Il controllo esatto C109 prova non associatività in tutti i 36×16 ordini, con testimoni dei tre indici di base e lati discordi.

Per quattro cubi polari in due coppie cancellabili separatamente, la riduzione di ogni coppia è una W come C91 indipendentemente dal suo ordine. C106 forza il nucleo K=W(b,b,h)+W(c,c,h)+b³ con b+c=a, e tr(b)=tr(c)=1. I rimanenti sei cubi coprono la slice centrale al loro rango pieno. Per ciascuna tangente si ha Q_W+B_W = a_i(Y)h se tr(a_i)=1; quindi F(Y)=(b+c)(Y)h è ancora di rango1. C109 prova ogni b a traccia1 (256 per mappa), c=b+a, i 16 ordini e i due fattori determinati (a,h), per 147.456 casi. In 24.576 casi la slice centrale residua ha rango6, ma nessuno ha flattening a sinistra di rango≤6. Dunque non si possono completare i sei cubi. Questa verifica **non richiede poli semplici**, soltanto le due cancellazioni separate.

## Caso di un'orbita polare più un cubo: ogni ordine

I quattro termini polari hanno lo stesso ordine k (né un singolo cubo né una singola orbita può cancellare il suo residuo primitivo da solo). Modulo2, le tre direzioni dell'orbita e il cubo sono tutte la stessa direzione: per vettori indipendenti l'orbita ha wedge nonzero; per un piano con due uguali è una W di rango3; per un piano con tre distinti è W(u,u,v)+W(v,v,u) con flattening di rango2. Nessuno dei tre casi dà il cubo richiesto come residuo primitivo.

Prendi pivot uguale a1, indica la direzione del cubo con d e le altre con d+α,d+β,d+γ. Queste differenze sono tutte valide coordinate 2-integrali del complemento di pivot e riducono zero in F2. Nella somma primitiva pesata, il grado1 in quel complemento dà δ=α+β+γ divisibile per 2^k. Il grado2 ordinato, guardando i primi due modi, è proporzionale a

    α⊗β − 2β⊗α − α⊗α − β⊗β

modulo 2^(k+1), dopo aver usato γ=δ−α−β. Se m è la minima valutazione di α,β, il grado2 ha valutazione esatta 2m (si verifica sulle due direzioni ridotte, sia dipendenti sia indipendenti). Ne segue 2m≥k, e il grado3 scompare dopo divisione per 2^k e riduzione. Se 2m>k o i due residui u,v al livello m sono dipendenti, il contributo wedge del cluster è zero e rimangono soltanto tre wedge regolari, impossibile. Quindi k=2m e u,v indipendenti; il wedge del cluster è esattamente quello di d,u,v. Questi sono tracefree, sia dalle riduzioni originali sia dal teorema Cartan con i tre altri wedge.

Il solo cubo polare, dopo la contrazione all'identità, deve avere slice integrale perché tutti gli altri sono regolari oppure tracefree. Quindi la traccia di d è divisibile per 2^k. L'identità binaria diag(B)=B(I,·) forza anzi la divisibilità per 2^(k+1): la slice polare ridotta è un multiplo di d⊗d, con d traceless; solo la diagonale la vede se nonzero. Dunque anche la derivata di grado1 residua è traceless. Il contributo del cluster a F, sottratto il suo wedge O(d,u,v), ha forma esatta

    (u+v)(Y) d + d(Y) η,

dove η è la derivata lineare più il coefficiente del cubo-base, assorbito in una W in caratteristica2. I nove cubi regolari devono essere trace-active e ortonormali. Pertanto è sufficiente esaminare le 795 scelte di rango≤2 della mappa F e marcare ognuna delle 4 orbite e ciascuno dei suoi tre fattori come d. Fra le 9.540 prove C111 **nessuna** ha la forma lineare indicata. Non occorre risolvere i coefficienti delle nove forme cubiche.

## Riproduzione

- C108: fmm_binary_cyclic_diagonal_template.py e il riconto delle mappe di rango1.
- C109: fmm_binary_cyclic_residual_cubes.py, risultato finale **C-FMM-109-F2-cyclic-residual-cube-consistency-orientations.json**, con entrambe le orientazioni per ogni orbita.
- C111: fmm_binary_cyclic_one_orbit_pole.py → C-FMM-111-F2-cyclic-one-orbit-pole.json.
- Nessun catalogo terrestre/flip o numerica è usato nel passo di esclusione.
