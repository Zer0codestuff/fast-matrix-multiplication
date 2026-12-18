# C-FMM-48 · I semi che saturano la copertura C47 non possono saturarla tutti nel calcolo

Considera il caso k=1 di C47 con tutte le orbite di lunghezza n. Qui si usa anche la **cancellazione**: se ogni seme tocca il massimo n^(3/2) dei coefficienti veri, quel seme ha una struttura rigida a brick. Un'ipotetica formula con esattamente n^(3/2) semi extremali, che copra ogni ciclo vero una sola volta, è impossibile per n>1. Più in generale, se tutte le orbite sono extremali e i cicli corretti sono normalizzati per canale, occorrono n² orbite, cioè n³ termini. Per ampiezze arbitrarie e tutte le orbite extremali si ottiene ancora un gap additivo. Non è un lower bound cubico per orbite one-hot arbitrarie: una formula può usare simultaneamente semi subextremali, ampiezze non separabili e molte sovrapposizioni.

## Classificazione dei semi extremali

In C47, uguaglianza n^(3/2) obbliga, per ogni x con gruppi non vuoti, `|P_x|=|Q_x|=sqrt(n)=t` (uguaglianza in Cauchy–Schwarz e in `min(n,ab)≤sqrt(n ab)`). In particolare n=t². Tutte le n paia `P_x×Q_x` toccano coefficienti veri e la mappa `(p,q)↦−p−q` è biiettiva su G in tale brick: per ogni r compare al più un q, e i possibili r sono n. Scrivendo h(r) per l'indice selezionato dal terzo fattore, l'insieme dei suoi valori è esattamente `x+Q_x`, di cardinalità t. Ruotando i ruoli, gli insiemi I_0,J_0,K_0 dei tre indici di coordinata outer selezionabili hanno tutti cardinalità t. Poiché il seme copre precisamente t³ cicli veri, li copre **tutti** su I_0×J_0×K_0.

Ne segue che ciascuna coppia di vertici di un lato ammette una variabile e che i loro n=t² gradi sono distinti (one-hot). Per esempio `I_0×K_0→G, (i,k)↦k−i` è biiettiva. Anche la mappa per **somma** su ogni coppia di vertici è biiettiva: una collisione a+b=a'+b' darebbe la collisione a−b'=a'−b nel corrispondente insieme di differenze.

## Riallineamento e normalizzazione obbligata

Nel riallineamento ciclico Q di C44 il seme è zero fuori dalle righe e colonne del brick. Al suo interno, l'entrata da `(i,j,k)` a `(i',j',k')` è presente sse `i+j+k=i'+j'+k'`, perché questa è l'equazione dei gradi. Tutte le coppie di lati esistono, quindi questo è esattamente un canale monomiale additivo sul brick. Se le ampiezze dei cicli veri sono normalizzate, C44 dà rank Q≤n (anzi n: per un indice del brick fissato, la somma degli altri due percorre G esattamente una volta).

Se una formula con tutte le orbite extremali ha `q=n^(3/2)` semi, la copertura n³ è saturata. Ogni ciclo vero compare in un solo seme: nel suo canale deve avere coefficiente esattamente 1. Dunque la normalizzazione è automatica. Sommando i riallineamenti, `n³=rank I≤q n=n^(5/2)`, una contraddizione per n>1. L'uguaglianza nel bound C47 (per k=1) è pertanto impossibile: obbligherebbe proprio tutte le orbite ad avere m=n, ogni copertura ad essere extremale e q=n^(3/2).

## Stabilità quando i semi sono ancora tutti extremali

Per un singolo brick, siano A_(ik), B_(kj), C_(ji) i coefficienti non nulli sulle coppie. Assorbi il fattore globale dell'orbita in A. Se falliscono esattamente d delle t³ condizioni `A_(ik)B_(kj)C_(ji)=1`, si può normalizzare il canale alterando al più 7d/t coefficienti di lato. Prova costruttiva: scegli indici ancora i0,j0,k0 e poni

```
A'_(ik)=1/(B_(k,j0) C_(j0,i)),
B'_(kj)=B_(k,j0) C_(j0,i0)/C_(j,i0),
C'_(ji)=C_(j0,i) C_(j,i0)/C_(j0,i0).
```

I nuovi prodotti sono 1. Il coefficiente A è già corretto quando l'equazione su j0 vale. B è corretto quando le due equazioni su i0, rispettivamente j e j0, valgono. C è corretto quando valgono le quattro equazioni su k0 a (i,j), (i,j0), (i0,j), (i0,j0), perché nel rapporto incrociato i fattori A,B si cancellano. Per ancore uniformi, numerosità attese di modifiche ≤d/t, 2d/t, 4d/t rispettivamente, per unione degli errori; quindi esiste una scelta con totale ≤7d/t.

Cambiare un coefficiente di lato altera un sottomatrice con un indice fissato nelle righe e uno nelle colonne, di ordine t²=n. Il rango del delta è al più n. Quindi rank Q≤n+7dt. Se una formula esatta ha q semi extremali e D=`q t³−n³` presenze vere oltre la copertura minima, un coefficiente vero non normalizzato può essere soltanto in una posizione coperta almeno due volte. In totale `Σ_j d_j≤2D` perché per molteplicità M≥2 si ha M≤2(M−1). Allora

```
n³ ≤ q n + 14 t (q t³−n³)
q ≥ (n³+14t n³) / (n+14t^4).
```

A t grande, rispetto alla semplice copertura q≥t³ questo forza circa t²/14 semi in più (circa n²/14 termini ulteriori). Non cambia l'esponente 5/2 e vale soltanto nella classe tutta extremale. Il caso esatto dicotomico senza sovrapposizioni è molto più forte e dà il fallimento cubico per la normalizzazione.
