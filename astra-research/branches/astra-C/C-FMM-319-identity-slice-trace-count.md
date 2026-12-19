# C-FMM-319 · Slice con l'unità: disuguaglianza sul numero di orbite, e rimozione dell'ipotesi all-active
 
Sia una formula ciclica esterna di MM3 in caratteristica zero, con p orbite noncubiche **tutte a wedge nonzero**, c cubi, m orbite a traccia attiva (almeno uno dei tre fattori valuta nonzero su I), ed e orbite multi-traccia (almeno due fattori valutano nonzero su I). Necessariamente
`m+e+c ≥ 9`.
 
Per ognuna delle m orbite attive, contrarre il suo wedge vero con I dà un bivettore semplice nonzero; il suo supporto è precisamente l'intersezione del piano tridimensionale dei tre fattori con l'iperpiano a traccia zero. La somma di tali bivettori è zero perché il wedge Kartan della moltiplicazione annulla I. Mettendo le due gambe di ciascun bivettore in una matrice A a 2m colonne, A J Aᵀ=0 per il pairing simplettico standard J; così rank(A)≤m. Sia D il suo span di colonna e F l'annullatore per traccia: dim F≥9−m.
 
Considera il prodotto con un ingresso I e l'altro in F. Ogni orbita interamente traceless scompare, perché ogni termine ha un fattore traceless valutato in I. In un'orbita con una sola gamba attiva, le altre due forme appartengono a D: dopo aver valutato la gamba attiva in I, la seconda valutazione in F le annulla. Un'orbita multi-traccia dà una mappa di rango al più uno: tutte e tre le restrizioni a F sono proporzionali, perché le loro differenze pesate dalla traccia appartengono al piano traceless che sta in D. Ogni cubo contribuisce al più uno. La mappa target `f↦I·f=f` ha rango dim F, quindi e+c≥dim F≥9−m.
 
**Conseguenza:** con p=7,c≤1,e≤1 e tutti i wedge veri, la stessa disuguaglianza impone c=e=1 e m=7. Si può dunque eliminare dal teorema C295 l'ipotesi preliminare che tutti e sette i wedge siano a traccia attiva: basta che siano nonzero, e l'attività si deduce. Questo esclude anche le firme con un'orbita interamente traceless e al più una multi-traccia, persino su ℂ indipendentemente da C295. Non copre orbite wedge-nulle, che non danno lo stesso piano traceless e possono contribuire alla slice identità.
 
Per p=6,c≤4,e=0 impone m≥5; se m=5, necessariamente c=4 e dim F=4, e le quattro forme cubiche generano F (saturazione della slice con I). Quest'ultimo sottoramo rimane aperto; per m=6 all-active è già escluso C185.
