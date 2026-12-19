# C-FMM-107 · Forma normale dell'eventuale cluster di tre cubi polari

Nella classe C106 (rango22 razionale, quattro orbite esterne e dieci cubi), se ci sono esattamente tre termini polari, devono essere cubi di ordini k,k,j con k>j≥2. Qui si rafforza: **j deve essere pari**, e dopo riduzione rimane un nucleo binario di rango5 specifico. È una condizione necessaria, non un'esclusione del cluster.

Normalizza i cubi primitivi con lo stesso pivot uguale a 1. Siano a,a+δ,a+η le tre direzioni, δ e η appartenenti al complemento di pivot e divisibili per 2, e s₁,s₂,s₃ gli scalari con valutazioni −k,−k,−j. Gli altri 19 termini sono 2-integrali e l'intero contributo dei tre poli è quindi integrale. La componente lineare nelle direzioni nonpivot (due modi ancora sulla direzione a) è ξ=s₂δ+s₃η, necessariamente integrale (la base a più il complemento pivot è unimodulare). Poni r=s₃/s₂, con valutazione k−j>0, così δ=−rη+s₂⁻¹ξ.

La componente quadratica nelle direzioni nonpivot, per qualsiasi delle tre posizioni di a, è s₂ δ⊗δ+s₃ η⊗η. Sostituendo δ, modulo2 dopo la cancellazione delle parti polari resta s₃(1+r) η⊗η, poiché i termini con ξ hanno valutazione positiva. Dal suo coefficiente primitivo segue 2 v₂(η)≥j. La parte cubica nelle direzioni nonpivot è allora divisibile per 2: il termine principale s₃(1−r²)η³ ha valutazione almeno 3v₂(η)−j≥1, e tutti i termini con ξ sono più divisibili. Se 2v₂(η)>j, resta soltanto il cubo base più una W, di rango≤3, impossibile perché 19+3<23. Quindi **j=2v₂(η)** e l'ordine minore è pari.

Ponendo e la direzione binaria primitiva di η, la riduzione del cluster è

    K = d a³ + W(a,a,ξ) + W(e,e,a),

dove W somma le tre rotazioni del prodotto e ξ ora denota la riduzione binaria. a ed e sono indipendenti per il pivot. I 12 termini noncubici sono a traccia zero, e i sette cubi regolari danno rango al più7 alla slice con identità. Il cluster deve quindi dare rango almeno2. Se t=tr(a), s=tr(ξ), u=tr(e), l'identità binaria diag(B)=B(I,·) di C104 impone

    (s+u) a + t (ξ+e) = 0.

Se ξ=α a+β e, β=0 forza t=u=0 e la slice del cluster è zero. Con β=1 il cluster è un'ovvia somma di ≤3 cubi, ancora insufficiente. Quindi a,e,ξ sono indipendenti. Segue t=0 e s=u; il rango centrale almeno2 impone s=u=1.

Per entrambi d∈{0,1}, K ha rango F₂ esattamente5; C107 certifica tutti i 343 prodotti nonzero e l'assenza di una somma in ≤4 tramite intersezione dei due insiemi di somme in ≤2, e dà un testimone di 5. C'è anche una forma ciclica di lunghezza5 esatta:

    K = W(a,a, ξ+e+(d+1)a) + (a+e)³ + e³.

L'orbita W e i restanti dodici fattori noncubici sono a traccia zero, i due cubi e,a+e hanno traccia1. L'algoritmo ridotto risultante ha quindi lunghezza24 (cinque orbite, nove cubi), non 23. La slice centrale è rappresentata esattamente da nove cubi a traccia1, che devono costituire una base ortonormale rispetto alla forma di traccia duale; in particolare tr(AE)=1 per le matrici che rappresentano a,e. Il rango generale F2=23 non elimina la lunghezza24, perciò la ricerca deve ora escludere o sollevare questa forma binaria molto più stretta.
