# C-FMM-09. Separatore Taylor a griglia e ricorsione razionale esatta, senza Bini

Credito interno: D ha isolato l'idea di sostituire i punti coalescenti di Pass con coefficienti di Taylor e poi usare uno strato di grado totale su copie tensorizzate; qui la applichiamo **dentro la singola griglia di C-FMM-05** per non duplicare il grosso tensore. L'esattezza del packing bilanciato specifico viene da C-FMM-07. È una route costruttiva allo stesso esponente, non un abbassamento dell'esponente né un record di rango pratico.

## Lemma esatto su coefficienti

Abbiamo un packing a sinistra comune *esatto* di W parole, le cui mappe sono T_i, in u sorgenti della stessa forma. Conserviamo lo strato con h minoranze in ciascuna metà: M=`comb(d,h)^2` tipi con L=`(c+1)^(2(d−h))` slot ciascuno, W=ML. Per q_j≥2, Q=`prod q_j≥M`, rappresentiamo ciascun tipo con un nodo i distinto nella griglia `prod [q_j]`. Siano A(z) la sua interpolazione sinistra vettoriale, A(i)=A_i, di multigrado al più `(q_j−1)`; e S la classe di multindici v con `0≤v_j<q_j` e `Σv_j=e`, scegliendo lo strato più numeroso. Il suo numero G è almeno `Q/(1+Σ(q_j−1))`. A ogni slot l di tipo i assegniamo G colonne indipendenti e il polinomio

```
B'_(i,l)(z)= Σ_(v∈S) B_(i,l,v) (z−i)^v .
```

Applichiamo il packing esatto a tutti i nodi di una seconda griglia con `2q_j−1` punti lungo l'asse j, concatenando le u sorgenti dello stesso punto in un prodotto a larghezza u. Per bilinearità, ricostruiamo esattamente ogni `T_i(A(z),B'_(i,l)(z))` (multigrado≤`2q_j−2`). Il coefficiente di `(z−i)^v` per `v∈S` è precisamente `T_i(A_i,B_(i,l,v))`, perché ogni monomio di grado positivo di A intorno a i alzerebbe il grado totale oltre e. La decodifica è lineare, senza alcuna divisione per parametro e senza limiti. L'uscita concatenata per tipo ha larghezza `J=L G`; ci sono β=`prod(2q_j−1)` sorgenti di larghezza u. Si rinominano ora le variabili indipendentemente sui tipi, come nella forma comune di Pass. L'implementazione su campi senza quei molti nodi richiede passare a un'estensione (sotto).

Per q_j=q costante, il coefficiente più grande di `(1+x+…+x^(q−1))^r` è al centro `e=floor(r(q−1)/2)`. Infatti la convoluzione di una sequenza simmetrica unimodale `a` di supporto `[0,m]` con un intervallo unitario di lunghezza q è simmetrica e ha differenza `a_k−a_(k−q)≥0` fino al suo nuovo centro. `G=Σ_(j≤e/q) (−1)^j comb(r,j) comb(e−jq+r−1,r−1)` è quindi computabile con r termini, anche se q è gigantesco.

## Γ, validità finita e costo esatto

Tensorizziamo con i due scambi di ruolo di Pass. Ogni mezzo turno ha `M³` target di lato Jn, e `β³` sorgenti di lato un, tutte nella forma comune di Pass (non il tensore aggregato H privo di simmetria, vedi C07). Poni

```
Γ = ceil(β³/M³);
R = floor(J/u)^2;
ρ = 1+3/(c−1);
ℓ_0=1, ℓ_(k+1)=ℓ_k+ceil((3ℓ_k−1)/(c−1)).
```

Per il primo mezzo turno prendi `n=J R x`; il lato delle sorgenti è `u J R x`. Dopo la simmetria canonica `(a,b)↔(b,a)`, applica il secondo mezzo turno Γ volte, riempiendo gli ultimi posti con zero, e prendi ogni volta `n=u R x`. Il lato finale è `u² R x≤J² x`; pad a `J² x` e `Γ² M³` sorgenti. La guardia `ct≥a+2b−1` per i due mezzi turni segue da `(c−1)t≥3ℓ_k−1`; e `ℓ_(k+1)≤ρℓ_k+1`. Tutto è esatto prima della composizione. Con k turni si parte da un solo prodotto (gli altri M³−1 zeri) di lato `v=J² R^k`, e si termina con al più `M³ Γ^(2k)` prodotti di lato `J²` e lunghezza ℓ_k. La valutazione polinomiale di Pass costa al più `(2ℓ_k−1)^(6d)` prodotti di matrici di lato J²; computandoli elementarmente otteniamo il limite di rango finito

```
rank MM_v ≤ M³ Γ^(2k) J^6 (2ℓ_k−1)^(6d).
```

Nessun passaggio Bini, né interpolazione in un parametro di degenerazione; **restano** le interpolazioni razionali in z e nelle variabili polinomiali terminali. Il limite `k→∞` serve solo a scegliere un intero k sufficiente, fissato poi nella base di ricorsione, non è un limite di tensori. Per c,d,r fissati con R>1 il quoziente asintotico è al più `[2 log Γ + 6d log ρ]/log R`.

## Scelta parametrica esplicita e confronto

Prendi `d=ceil(c³ log c)`, `h=floor((d+1)/(c+2))`, `r=ceil(c log c)`, `q=ceil(M^(1/r))`; log naturale. `log M=Θ(c²(log c)²)`, quindi `log q=Θ(c log c)`, `Q/M≤(1+1/(q−1))^r=1+o(1)`. Inoltre `log Γ=O(r)`; `log (Q/G) ≤ log(1+r(q−1))=O(c log c)`; `log(W/u)=2d log(1+2/c)+O(log d)=4c² log c+O(c log c)`. Si ottiene `log R=8c² log c+O(c log c)` e `6d log ρ=18c² log c+O(c log c)`, dunque `9/4+O(1/c)`.

Per precisione `δ>0`, poni `c=Θ(1/δ)` con costante abbastanza grande, così che il limite scorso sia ≤`9/4+δ/2`. `ℓ_k=O(cρ^k)` e i fattori iniziali in log-rango sono `O(d log c)=O(c³(log c)²)`. Il margine per turno è `Ω(δ log R)=Ω(c log c)`, perciò `k=O(c² log c)` basta; `log v=O(c⁴(log c)²)`. Su Q, `v≤2^{O(δ^(−4) log²(1/δ))}` in questa parametrizzazione; non rivendichiamo un esponente migliore di 4 per altri metodi o la migliore costante. Su un campo infinito (o finito sufficientemente grande) si scelgono direttamente i nodi. Su F_q piccola basta un'estensione di grado `D=O(log_q max(2q_grid−1,2ℓ_k−1))`; una decomposizione di rango r0 sul campo esteso scende con al più D³ r0 prodotti tramite basi e una proiezione lineare che fissa 1. Il suo `log D^3` è `O(log c)` per la scelta sopra, e si assorbe nel margine aumentando k di una quantità trascurabile. Ciò distingue esattezza della bilinearità in estensione dal costo in campo base. Su Q si possono cancellare denominatori dopo aver fissato la base per ottenere la ricorsione intera con divisione esatta per una costante, come in Pass.

Il primario [Shpilka, TR26-281, §§5.2, 6, 7](https://eccc.weizmann.ac.il/report/2026/281/download/) pubblica già una base `2^{poly(1/δ)}`: usa separazione di Fourier con radici dell'unità, una degenerazione di peso `(j−i)^2` e compone prima dell'interpolazione finale; tratta i campi piccoli per estensione e discesa. I passi di separazione controllati non usano Taylor e uno strato di grado totale. Shpilka osserva esplicitamente che anche Pass dà una base `2^{poly(1/δ)}`. Il fatto più distinto qui è la **composizione interamente esatta e senza parametri di degenerazione**, direttamente razionale su Q, con un limite di base scritto esplicitamente. Non abbiamo ricavato dai suoi O(1) un confronto quantitativo di basi ottime. Non è stato svolto uno spoglio completo per stabilire primato del trucco di Taylor.

**Prior art più vicino.** [Houxi Lü, arXiv:2610.18914v1, Prop. 2.1](https://arxiv.org/html/2610.18914v1) usa già l'anello troncato `F[u]/u^n`, la lettura locale `a_i+εu` e `M+n−1` valutazioni. A `ε=1` la sua famiglia locale è la mappa triangolare di moltiplicazione per il Taylor `A(a_i+u)` su quella base. La triangolarità stessa non va rivendicata in isolamento; il suo teorema estrae il termine ε=0 con una degenerazione. Qui isoliamo esattamente il grado omogeneo sulle due gambe, in più dimensioni, e componiamo con il primo packing a peso esatto C07. Non si pretende originalità assoluta rispetto a fonti non controllate.

Il passaggio astratto da una degenerazione combinatoria a uno zeroing out a livelli di peso era già noto: [Baitian Li, arXiv:2611.04175, Appendice A.1, Lemma A.4](https://arxiv.org/html/2611.04175), rimanda ad Alman–Williams. I due fatti (il Taylor triangolare di Lü e l'eliminazione astratta tramite strati) preesistono; il punto verificato qui è la loro applicazione specifica al packing bilanciato con **griglia dimensionata**, che consente i conteggi e certificati finiti dei C09/C10. Nessuna novità sull'esponente.
