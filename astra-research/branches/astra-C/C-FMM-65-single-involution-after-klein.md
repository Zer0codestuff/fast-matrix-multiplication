# C-FMM-65 · Rompere una simmetria Klein salva una via di ricerca, ma vincola la firma 22

Dopo C62, manteniamo **una sola involuzione interna** della formula di Laderman, quella che scambia due coordinate ai vertici B,C e lascia A fisso. Non è più il Klein escluso. Abbiamo verificato la formula seed sulle 729 entrate e ricalibrato la gradazione singola (369 equazioni): Laderman ha **10 coppie e 3 fissi**, tutti e tre i fissi in grado (0,0,0). Il pilot rimuove un fisso e ricerca 10 coppie +2 fissi, mettendo a disposizione anche perturbazioni nel kernel del Jacobiano. Non vi è un nuovo rango 22.

## Esclusioni esatte dalla proiezione a rango 11

Il vertice A non ha grado dispari; i vertici B,C hanno ciascuno 2 dimensioni pari e 1 dispari. Il pattern (0,0,0) contiene MM_(3,2,2), rango 11 (Hopcroft–Kerr), e **non** usa la coordinata Y dispari→dispari, che pure sta nel grado0 di Y. Il pattern (1,0,1) usa soltanto tale coordinata Y e un prodotto scalare di dimensione 3: rango3.

Se (0,0,0) riceve esattamente 11 termini proiettati nonzero, ciascuno dei loro fattori Y0 ha zero nella coordinata dispari→dispari. Infatti, il tensore è di rango 11 con decomposizione di lunghezza11; i prodotti a due lati X0⊗Z0 sono indipendenti (una dipendenza farebbe fondere una componente e darebbe rango≤10). La coordinata Y fuori dal supporto è un'identità lineare zero via questi 11 prodotti, quindi ciascun coefficiente è zero.

- **11 coppie, nessun fisso:** tutto il blocco 000 deve essere saturo con 11, e nessuna coppia può produrre il pattern (1,0,1). Impossibile.
- **10 coppie +2 fissi:** se zero/uno dei fissi è a 000, allora 000 ha o ≤10 (impossibile) o esattamente11. In quest'ultimo caso tutte le coppie sono attive e non contribuiscono al grado dispari→dispari; l'altro fisso dà rango al più1 a (1,0,1). Quindi entrambi i fissi devono essere a 000. Per la stessa ragione, **tutte 10 coppie** devono contribuire a 000: se una manca, gli 11 contributori vietano loro t≠0 e la coppia inattiva non può dare rango3.

Con 12 proiettati 000, la coordinata Y dispari→dispari deve quindi essere una relazione nonzero fra i prodotti X0⊗Z0. Il loro span ha dimensione ≥11 per minimalità del tensore 000, e la relazione impone ≤11, perciò è **unica** a scala. Il suo supporto include almeno tre coppie, e ogni rimozione in quel supporto dà una formula ottima a 11 per MM_(3,2,2), mantenendo invariati gli altri prodotti a due lati. Questo è un vincolo esatto e una pista utile, non una classificazione di tutti gli algoritmi a 11.

**Riproduzione pilot:** `python3 fmm_involution_laderman_search.py --out C-FMM-65-single-involution-laderman22-pilot.json` nell'ambiente locale. Le soluzioni con errori piccoli ma norme in crescita non vengono arrotondate o annunciate come rango esatto. Le altre firme con 9 o meno coppie non sono escluse qui.
