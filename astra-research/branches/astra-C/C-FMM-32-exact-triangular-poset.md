# C-FMM-32 · Supporto esatto dell'errore di Pass e ottimalità delle maschere di coordinate

Per il primale di C07 poni `s=a+b−1` e prendi il passo t con `ct≥s+b`. Numeriamo le uscite Full con `j=0,…,c` e i coefficienti dell'input Mid con `h=0,…,s−1`. L'errore Mid→Full `j` dipende **esattamente** dai coefficienti di Q nell'intervallo

```
F_j = [ max(0,jt−s), min(s−1, max(a−2,jt−1)) ] ∩ Z,
```

interpretato come vuoto quando gli estremi sono invertiti. Il suo kernel sul blocco Mid, se si richiede cancellazione **per ogni** A, è esattamente il sottospazio `Q_h=0` per `h∈F_j`. Per più uscite Full richieste simultaneamente, si prende l'unione degli intervalli. `C-FMM-32-triangular-support-audit.json` riconta dalla formula effettiva 10.800 blocchi di coefficienti in 240 istanze senza scarti.

## Dimostrazione dell'intervallo

Per l'input solo Mid valuta un monomio `A=z^ell`, un monomio `Q=z^h`, e scrivi `h=kt+r`, `0≤r<t`. Il solo blocco di packing W non nullo è quello k, con esponente `b+ell+r`. La somma traslata ha esponente `P=b+ell+h`. La ricorrenza di Pass prima di attraversare k (`j≤k`) conserva il monomio solo se `P<s`; dopo averlo attraversato (`j>k`), sottrae esattamente il monomio e lo conserva se e solo se `P≥max(s,jt)`. Infatti, se P<s si cancella con la copia già presente in Z₀, e se P≥s il monomio sottratto entra in `[0,s)` alla prima traslazione quando permane fino a j (`b+ell+r<s+t` sempre). Gli esponenti per h differenti sono distinti a ell fissato, quindi ogni h che ha un testimone non si può cancellare con altri coefficienti di Q. Unire su `0≤ell<a` dà l'intervallo: prima di k sono gli h `jt≤h≤a−2`, dopo sono quelli `max(0,jt−s)≤h≤min(s−1,jt−1)`.

In particolare l'arco Mid→Full è presente per `j=0` sse `a≥2`, e per `j≥1` sse `jt≤2s−1`. Con la scelta minima `t=ceil((s+b)/c)`, tutti gli archi sono presenti appena `a≥c+1` (perché `ct≤s+b+c−1≤2s−1`). I giri iniziali più piccoli possono avere Full isolati ed è falso assumere quella completezza senza condizione. Nel duale il grafo è esattamente trasposto dopo lo scambio di tipi.

## Quando completo, lo strato C07 è già la miglior maschera

Con tutti gli archi presenti, nella direzione primale il poset ha un massimo Mid sopra ciascuna delle `c+1` copie Full; il duale è il poset opposto. Per il prodotto di d primali e d duali, una stessa maschera di parole sulle variabili destre in ingresso e sui blocchi di output è esatta **sse** è un'antichain di questo prodotto di poset. Diagonali e blocchi di errore ammessi sono tensori non nulli localmente, e per una coppia di parole il blocco è il loro prodotto tensoriale; non esiste una somma di canali che possa cancellare un blocco fra due parole confrontabili.

Una coppia primale+duale ammette una decomposizione in catene simmetriche: collega ogni minima pari a una massima passando per la cella diagonale fra le due copie Full/Mid etichettate con lo stesso indice; tutti gli altri elementi di rango 1 sono singleton. Il prodotto di catene ammette ancora una decomposizione simmetrica: in un rettangolo si prende il bordo formato da prima riga e ultima colonna come una catena dagli estremi, e si ricorre sul rettangolo interno. Otteniamo quindi una decomposizione del prodotto in catene ciascuna attraversante lo strato centrale. Ogni antichain ha al più un elemento per catena; lo strato centrale C07 ha esattamente una parola per catena e raggiunge il massimo.

Il limite è specifico a **maschere di coordinate con gli stessi blocchi in ingresso e in uscita**, non a combinazioni lineari tra parole, interpolazioni diverse, t deliberatamente sovradimensionato o a scelte di strato con rami diversi. Gli intervalli espliciti permettono di testare tali varianti senza scansioni euristiche dei coefficienti.

## Decoder migliorato: dopo l'output Mid restano solo i lembi e le cuciture

Il polinomio telescopico è `tot = A P_0 − z^(ct) A P_c + z^b A Q`. Quindi **tutti** i suoi coefficienti `s≤P<ct`, non soltanto la finestra Mid richiesta, danno gratuitamente i coefficienti `l=P−b` di `AQ`. Per l'uscita Full j e coordinata i poniamo `P=i+jt`, `l=P−b`. Se `s≤P<ct` e `l<jt` (cioè `i<b`), la contaminazione è `−(AQ)_l` completa: basta sommare `tot_P` allo slot, senza nessun nuovo prodotto e senza influire sui Full veri.

Dopo questa correzione, una componente d'errore residua usa soltanto:

- il prefisso `h<a−1`, se `P<s`;
- il suffisso `h≥b`, se `P≥ct` (segue da `ct≥s+b`);
- la finestra `jt−(a−1)≤h<jt` nella cucitura j, se `s≤P<ct` e `i≥b`.

Nell'ultimo caso, scrivendo `i=b+r`, il residuo è esattamente `−Σ_(v=1)^(a−1−r) A_(r+v) Q_(jt−v)`. È un piccolo prodotto troncato di lunghezza al più `a−1`, non una convoluzione di lunghezza b. Per `a=1` non resta alcun errore. Si può completare esattamente un mezzo turno calcolando a parte le cuciture e due lembi, ma il costo di queste correzioni in una ricorsione bilanciata non è stato eliminato. `C-FMM-32-seam-correction-audit.json` riconta sia prima sia dopo la correzione sui monomi e certifica i supporti. Questa via è particolarmente pertinente se `a≪b` o i prodotti stretti si possono innestare nello stesso circuito senza un altro giro intero.

## Una variante positiva: mezzo turno univariato esatto con spaziatori

Scegli una lunghezza di blocco `t≥1`, poni `T=t+a−1`, `k=ceil(s/t)` e supponi `(c−k)T≥s`. Invece di impacchettare Q senza spaziatori, spezziamolo in k blocchi `Q_j` di lunghezza al più t e codifichiamo le c sorgenti Full di lunghezza destra `b+T` come

```
E_j=P_j−z^T P_(j+1)+z^s Q_j,
```

con i blocchi Q oltre k uguali a zero. Il termine `z^s Q_j` ha lunghezza ≤`s+t=b+T`, quindi entra esattamente nella sorgente. La telescopia dei prodotti `W_j=A E_j` produce

```
Σ_j z^(jT) W_j = A P_0−z^(cT) A P_c + z^s Σ_j z^(jT) A Q_j.
```

I prodotti `A Q_j` occupano intervalli disgiunti di lunghezza T, tutti fra s e `cT−1` per la guardia, quindi si estraggono **interamente e separatamente**. Sommarli con passo t (non T) ricostruisce AQ e il Mid; sottrarli dai W lascia solo la telescopia dei Full e recupera tutti `c+1` Full. È un mezzo turno univariato esatto sopra **ogni campo**, senza strato bilanciato per l'esattezza locale e senza trasformate o divisioni. Questa non è la stessa guardia di Pass: il costo è `T=t+a−1` e funziona bene soltanto quando `a≪b/c`. Basta `t=ceil(2s/(c−1))` per la guardia se `c>1`. In regime bilanciato T non è piccolo e non si ottiene un nuovo esponente o una nuova frontiera. Audit `C22_spaced_exact_packing.py`: 80 istanze, 100.000 coefficienti esatti.

### Variante più economica se un Mid intero entra in una sorgente

Se `T≥a−1`, allora una sorgente di lunghezza `b+T` può ospitare **tutto** il Mid lungo s. In uno dei c `E_j=P_j−z^T P_(j+1)` aggiungi `z^u Q`, `0≤u≤T−a+1`. Basta che `[jT+u,jT+u+a+s−1)` sia contenuto nella finestra osservabile `[s,cT)`. Si legge tutta AQ, la si sottrae nella sorgente j e la telescopia produce i Full. La condizione di spazio scala come `T≈max(a−1,(a+2s−1)/c)`, senza spacchettare Q. Si possono inserire **più Mids indipendenti** usando sorgenti distinte e intervalli disgiunti nella stessa finestra. Questo dà tradeoff esatti a granularità variabile, ma non elimina il vincolo `T≥a−1` nel regime bilanciato. `C22_one_block_exact_packing.py` verifica le identità finite.
