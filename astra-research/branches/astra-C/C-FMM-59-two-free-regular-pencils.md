# C-FMM-59 · Due libere e tutti i piccoli al grado0: almeno due pencil devono essere singolari

Stesso modello Klein denso. Consideriamo la firma residua **2 libere, 6 coppie, 2 fissi**, tutti i piccoli attivi al grado0, con due coppie per ciascuna retta. Il conto C57 riduce a questo l'unico profilo a due libere e tutti i piccoli attivi a 000 (fatte salve firme già escluse da C51). In questa firma, **se almeno due dei tre pencil annihilatori dei fattori grado0 liberi contengono una matrice invertibile, non esiste la formula a 22**. Quindi una costruzione in questo profilo dovrebbe imporre almeno due pencil interamente singolari, oppure lasciare qualche orbita piccola spenta sul grado0.

## Spazi imposti dalle tre pure

Per ogni carattere nonzero a, il vero puro ha esattamente quattro addendi disponibili: le due libere e le due coppie di carattere a. I quattro coefficienti nel fattore 0 devono formare una base. Siccome i tre veri puri hanno fattori 0 distinti, in ogni fattore i due proiettati liberi al grado0 sono indipendenti; chiamiamo U_A,U_B,U_C i loro span di dimensione2, e S_A,S_B,S_C gli annullatori nelle matrici dei corrispondenti ingressi.

Il misto del grado a richiede entrambe le scalari libere nonnulle (nessun piccolo attivo a 000 può contribuire nel misto). Sui t scalari nonnulle del vero puro, i due zeri impongono che le direzioni vettoriali in ciascun fattore siano al più `t−rank(colonne_0 attive)`. Se t=2 non si generano quattro prodotti indipendenti. Se t=3 è necessario rango 1 su **entrambi** i lati vettoriali sugli attivi (altrimenti i tre prodotti attivi non sono indipendenti); l'insieme dei tre attivi contiene quindi una libera e le due coppie. Se t=4 entrambi i ranghi delle quattro colonne sono ≤2. In entrambi i casi i due lati vettoriali delle coppie sono **contenuti nei relativi U**, poiché le due libere di quel lato sono indipendenti. Il lato scalare può avere una componente fuori U nella sua proiezione grado0.

Ne segue che, al grado0, proiettando qualunque due lati sui propri S, restano **soltanto i due fissi**: ogni libera si annulla e ogni coppia tocca almeno uno dei due lati proiettati tramite U. Pertanto la moltiplicazione ristretta ad ogni paio di pencil ha rango≤2 e, in particolare, span d'uscita ≤2.

## Due pencil regolari impongono coordinate diagonali

Se S_A e S_B contengono invertibili, normalizza P_A,P_B in identità tramite le basi dei tre vertici. Allora 2D e la dimensione dello span dei prodotti ≤2 implicano S_A=S_B=D, un'algebra commutativa 2D con unità. È diagonale dopo cambio di base: l'alternativa duale-doppia ha moltiplicazione di rango3 (un prodotto di rango2 con unità e dimensione 2 è coordinatewise, quindi non ha nilpotenti). In queste basi, i due fissi proiettati sulla coppia A,B devono essere i due prodotti **diagonali**: la decomposizione di rango2 del tensore diagonale è unica a scalature/permutazioni, come si vede dallo span a due assi dei prodotti di ingresso. In particolare i loro fattori C sono le due coordinate diagonali esatte. Dal limite per gli altri paia, D·S_C = S_C·D = S_C; quindi S_C è un bimodulo di D, spaziato da due unità di matrice. Se non fosse il sottospazio diagonale, la proiezione diagonale di S_C avrebbe kernel, e i due fissi non potrebbero rappresentare un prodotto con l'identità di S_B su quel kernel. Dunque S_C è diagonale. Le altre proiezioni confermano che anche i fattori A,B dei due fissi sono esattamente diagonali. Per simmetria basta qualsiasi coppia regolare.

Tutti gli U_i sono allora gli spazi off-diagonali. Nella proiezione grado0 con diagonale su un solo lato, l'unico contributo non fisso è delle due coppie con quel lato scalare; deve essere esattamente i due cicli con due variabili off-diagonali. Per ciascun indice i=0,1 si normalizza perciò la coppia del grado del vertice intermedio a: i due fattori vettoriali grado0 sono E_(i,1−i) ed E_(1−i,i), e il lato scalare ha parte diagonale E_(i,i) (più una coda off-diagonale). Il puro vero impone che i due fattori vettoriali di grado a di quella coppia siano multipli di e_i con prodotto unitario. Non si presume che le code off-diagonali siano zero.

## I tre misti forzano il determinante sbagliato

Scrivi G_X,G_Y,G_Z∈GL2 con colonne i due proiettati liberi grado0 nelle basi off-diagonali (E01,E10). Per il grado a del vertice dispari intermedio X→Y, scrivi z^(a) per le due scalari libere nel terzo fattore, e P^(a),Q^(a) per le due matrici di colonne dei vettori liberi di grado a in X,Y. I due z^(a) sono nonzero per il misto. Anche le due scalari delle coppie a sono nonzero: se ne mancasse una, gli zeri puri e l'indipendenza dei proiettati liberi obbligherebbero le due colonne di ciascuno P,Q a stare su una direzione e i due prodotti liberi sarebbero proporzionali, contro le quattro direzioni del puro.

I due zeri puri danno, con λ,μ diagonali invertibili (scalari delle coppie insieme alle loro riscalature) e J la matrice di scambio,

```
Q^(a) = −diag(λ) G_X^(−T) diag(z^(a))^(−1),
P^(a) = −diag(μ) J G_Y^(−T) diag(z^(a))^(−1).
```

Per esempio `G_X diag(z) (Q^(a))^T + diag(λ)=0`; il secondo lato ha J perché gli indici off-diagonali delle coppie sono scambiati. Considera il misto in cui X è scalare (gli estremi A,B dispari, C pari). Gli altri due fattori usano Q^(B), P^(A); entrambi nelle rispettive formule dipendono dallo stesso G_X. Il misto è (Q^{(B)} mathrm{diag}(z^{(C)}) (P^{(A)})^T=I), non essendoci addendi piccoli. Quindi

```
G_X^(−T) diag(z^(C)/(z^(A) z^(B))) G_X^(−1)
```

è una matrice simmetrica antidiagonale invertibile. Invertendo, il prodotto G_X D G_X^T con D diagonale invertibile ha diagonale nulla. Per (G_X=[[a,b],[c,d]]) invertibile implica ad=−bc (tutti gli elementi sono nonzero, altrimenti le due equazioni diagonali e D invertibile danno zero su un'intera riga). Idem G_Y,G_Z per rotazione.

Nel puro vero del grado a, le due coppie coprono le coordinate diagonali del prodotto esterno, quindi i due prodotti liberi devono essere indipendenti **proiettati sulle coordinate off-diagonali**. Ma con G_X=[[a,b],[c,d]], G_Y=[[e,f],[g,h]], le formule sopra danno le due colonne off-diagonali proporzionali a `(f b,h d)` e `(e a,g c)` a meno di due scalature di riga comuni. Il determinante è `bc fg−ad eh=0` perché ad=−bc ed eh=−fg. Contraddizione.

I casi con pencil singolari non sono chiusi: non si può dedurre un'esclusione della firma 2/6/2 senza analizzarli, né trasferire il ragionamento ai casi con coppie spente al grado0.
