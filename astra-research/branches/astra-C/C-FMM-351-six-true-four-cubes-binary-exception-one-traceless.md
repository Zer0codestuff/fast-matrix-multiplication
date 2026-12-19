# C-FMM-351 · p6+4, una eccezione binaria e tre cubi centrali più uno traceless: esclusione complessa

Supponi F diagonale 3D, sei wedge veri/attivi, una sola eccezione a esattamente due tracce, tre cubi nonzero sul centro e un cubo completamente traceless z³. Come in C331, il Fermat centrale forza i tre nodi dei cubi sulle tre coordinate. L'eccezione non contribuisce su F³ e ha un'uscita w∈D=F^⊥ su F². Confrontando i termini misti tra idempotenti si forza il suo nodo sulla coordinata 1, con formula `cyc(P₁+u,P₁+v,w)`. I cubi centrali sono P₁−w,P₂,P₃. La sola slice modificata è β₁, con H=v⊗w+w⊗u+w⊗w.

## Cinque coppie normali indipendenti
Nel loro kernel sinistro K, r giace nella compressione uscente di 1. Come in C331:
`w(r)(u(r)+v(r)+w(r))=0,quad w(r)(3u(r)v(r)-w(r)^2)+z(r)^3=0`.
Se w si annulla identicamente su K, H(K,·) è al più una retta. Altrimenti w divide z³ nel polinomiale di K, quindi z|K=c w|K. Allora u+v=−w e uv è un multiplo di w² su K, quindi u,v sono proporzionali a w su K (la fattorizzazione nel campo delle funzioni ha radici costanti). Ancora H(K,·) ha dimensione≤1. Essendo β_I nondegenere, K ha dimensione1; dualmente L. Quindi si riottengono le cinque coppie indipendenti e (A=β₁−Q₂−Q₃=H+R₁) con rank(Q₂)+rank(Q₃)≤1 come in C331.

## Le due slice sul blocco esterno
Definisci (X=langle13,23angle), (Y=langle31,32angle) come covettori e considera le slice con f=E12,E21 e con ultimi due argomenti esterni, proiettate a X×Y e poi modulo la diagonale (13⊗31,23⊗32). Le vere slice residue sono 23⊗31,13⊗32 in questa sequenza. Il cubo z³ può fornire al più una direzione (z_X⊗z_Y) nel quoziente.

Le coppie ordinarie di β₂,β₃ non forniscono nulla in questo quoziente: se f interroga la forma centrale, la parte esterna della coppia è orientata correttamente per i supporti esterni ma è diagonale (per β₂ in 23⊗32) o è in Y×X (β₃). Se f interroga una gamba traceless di β₂, l'altra gamba entra nel lato opposto e la sua proiezione X×Y è zero (una forma uscente esterna deve essere nella colonna, o una entrante nella riga). Con β₃ f non può interrogare nessuna gamba traceless.

### Se rank Q₂+rank Q₃=1
Scambia 2 e 3 per Q₂ rank1. Dalla saturazione di rango, w è interno al piano 12,21, v ha parte esterna in X, u parte esterna in Y (C331). L'eccezione ternaria su D non contribuisce nel blocco X×Y: se w viene interrogata negli argomenti esterni è zero; se viene interrogata in f la sua coppia u⊗v è in Y×X. Il cubo P₁−w è anch'esso zero negli argomenti esterni. Almeno una gamba di Q₂ è puramente interna: se w ha componente 21 allora la sua gamba sinistra lo è, se ha componente 12 allora la destra lo è. Ne segue che la parte (R₁|_{X×Y}=13⊗31), perché A vi vale 13⊗31 e H si annulla in quel blocco con w interno. Inoltre R₁ ha la sua parte sinistra esterna in X e la destra in Y (supporti di A). Quindi le sue valutazioni con f in una gamba traceless si annullano nel blocco X×Y per l'argomento precedente. Le due vere direzioni nel quoziente non possono essere fornite dal solo cubo z.

### Se Q₂=Q₃=0
Se rank H=1, H e R₁ hanno supporti O₁/I₁ per saturazione. Inoltre u∥w oppure v∥w. Nel primo caso w∈I₁, v∈O₁+⟨w⟩; nel secondo duale. Quindi tutti i contributi dell'eccezione e del suo cubo, ristretti al blocco esterno X×Y, possono occupare soltanto la diagonale 13⊗31. R₁ pure (e le valutazioni con f in una sua gamba traceless sono di proiezione zero). Impossibile come sopra.

Se rank H=2, C331 mostra che esattamente uno fra il supporto sinistro e quello destro di H è contenuto in O₁/I₁ rispettivamente. Assumi per dualità quello sinistro: v,w∈O₁, u∈I₁+⟨w⟩, e R₁ ha sinistra in O₁, destra in I₁+⟨w⟩. L'eccezione e P₁−w danno sempre una parte esterna X×Y soltanto diagonale, anche quando f interroga una gamba traceless. R₁ con f nella forma centrale dà soltanto una diagonale; f nella gamba destra può dare t⊗y, ma la parte y esterna in X rende la colonna Y nulla. Con f nella gamba sinistra può dare z₁⊗t (z₁ nome della sua gamba destra), che può contribuire alla direzione 13⊗32 soltanto per f=E12 (l'unica coordinata interna di O₁) e **mai** alla direzione 23⊗31. Dunque la slice con f=E21 richiede al cubo z proprio una direzione 13⊗32 nonzero e senza componente 23⊗31. Ma allora il cubo non può fornire la componente 23⊗31 nel caso f=E12. Contraddizione.

**Limiti:** l'ipotesi F split e la configurazione dei cubi sono essenziali; non si stanno escludendo tutti e quattro i cubi trace-active, né il tipo duali×campo.
