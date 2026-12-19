# C-FMM-104 · Rank22 ciclico a quattro orbite: esclusi esattamente due termini polari razionali

Sia data un'ipotetica formula razionale di lunghezza22 per MM3, stabile sotto il ciclo esterno dei tre fattori. Supponiamo che abbia quattro orbite cicliche di taglia3 e dieci cubi fissi. Allora **non può avere soltanto due tensori semplici 2-adicamente polari**. Ne segue che una formula razionale in questo settore, se esiste, deve avere almeno tre termini polari. La condizione è sui tensori semplici, indipendente da come si scalano separatamente i loro tre fattori. Non si presume che tutte le formule 22 siano cicliche, e non si escludono tre o più poli.

## Riduzione tangente in una nuova orbita ciclica

La valutazione tensoriale è costante lungo un'orbita ciclica di tre elementi. Dunque, se sono esattamente due, entrambi i termini polari sono cubi fissi. Per C91 hanno lo stesso ordine del polo e si cancellano modulo 2^k fattore per fattore, in pivot normalizzato. Poiché sono cubi, anche i tre vettori normalizzati di ciascun termine coincidono internamente, a parte l'unità scalare globale. La loro riduzione combinata è quindi

    w⊗a⊗a + a⊗w⊗a + a⊗a⊗w

con w e a indipendenti in F2: un'eventuale derivata scalare pura a^3 si distribuisce fra le tre gambe (3=1 in F2); se i vettori risultassero dipendenti, la parte dei poli avrebbe rango≤1/mod2, contraddicendo il rango F2=23. Le altre 20 moltiplicazioni riducono tutte nonzero per la stessa soglia. Abbiamo quindi 5 orbite di taglia3 più 8 cubi in F2; la quinta orbita ha due fattori uguali.

## Un vincolo binario esatto sulle slice centrali

La forma alternante di Cartan in F2 ha ancora rango wedge4, e le quattro forme di qualunque espressione minima annullano l'identità in tutti i fattori. La prova C100 passa alla chiusura algebrica di F2: 3 è invertibile, la forma di traccia resta nondegenerata su sl3, il calcolo di Jordan del rango dell'aggiunta non cambia, la proiezione della Segre è un embedding poiché il centro evita secanti e tangenti, e la prova sui bivettori usa una forma **alternante** nondegenerata (rango isotropo identico in caratteristica2). L'upper deriva dalla formula intera verificata Ballard–Ikenmeyer–Landsberg–Ryder, ridotta modulo2 e mappata in Λ³. La mappa ciclica in Λ³ dà un fattore 3=1: ciascuna orbita con due fattori uguali contribuisce zero, e i cubi pure. Quindi le altre quattro orbite devono dare i quattro wedge minimi e sono integralmente a traccia zero modulo2.

Prendi la slice B=T(I,·,·). In coordinate matriciali su F2 vale

    diag(B) = B(I,·) = il funzionale traccia,

perché tr(Y²)=tr(Y)² in caratteristica2. Ogni cubo verificato singolarmente contribuisce la stessa forma lineare a diag(B) e a B(I,·): per v, si ottengono rispettivamente tr(v) v e tr(v)^2 v, identiche in F2. Le quattro orbite senza traccia non contribuiscono. Per l'orbita tangente, ponendo t=tr(a), s=tr(w), si ha

    B_tangente = s a⊗a + t(a⊗w + w⊗a),
    diag(B_tangente) = s a,
    B_tangente(I,·) = t w.

Quindi s a = t w. Per l'indipendenza di a,w segue s=t=0, cioè anche l'orbita tangente non contribuisce alla slice B. Rimangono soltanto otto cubi, ma B è la forma nondegenerata tr(YZ) di rango 9. Contraddizione.

**Lemma separato:** una formula ciclica minima F2 di MM3 con cinque orbite noncubiche e otto cubi non può contenere alcuna orbita noncubica con due fattori uguali. Più in generale, lo stesso ragionamento funziona per tale orbita con vettori proporzionali (su F2 coincide con uguali), senza imporre che sia arrivata da un sollevamento. Questo è un'ostruzione al primo passo di costruzione di una formula razionale a due poli; non usa negativi di catalogo o flip campionati.
