# C-FMM-05. Rompere lo sharing per tipi, con interpolazione a griglia

**Risultato:** versione più economica sul grado della degenerazione di [Pass, Lemmi 2.6–2.8 e Teorema 4.1](https://arxiv.org/html/2610.28627v1). Non è un nuovo esponente, una verifica completa dell'algoritmo a scala grande né un record finito. I risparmi certificati qui riguardano il grado *limite superiore* necessario alla conversione di Bini in questa costruzione; non sono un lower bound sul grado effettivo della ricetta pubblicata.

## 1. Scegliere uno strato, usare tutte le sue copie

Fissiamo `h` tra 0 e `d`. Le parole bilanciate con `h` Mid nella prima metà e `h` Full nella seconda hanno `M = comb(d,h)^2` tipi distinti, e ciascun tipo contiene esattamente `L = (c+1)^(2(d−h))` parole. Poniamo `W = M L` e `u = c^(2d)`. Le parole di uno stesso tipo definiscono già la stessa mappa `T_i`, senza alcuna rinomina. La ricetta di Pass ha una sola sinistra comune a **tutte** le `W` parole. Il nostro obiettivo è dare una sola sinistra privata a ciascuno dei `M` **tipi**, mantenendo tutte le `L` colonne di uno stesso tipo dentro il medesimo bersaglio. Dopo la separazione si rinomina come in Pass. Non uniformiamo le slice a sinistra fissa tra tipi distinti: C-FMM-03 resta valido.

## 2. Separatore generale

Scelti interi `q_1,…,q_j ≥ 2`, poniamo `Q=prod q_k ≥ M`. Inseriamo i tipi in nodi distinti `i` della griglia `prod [q_k]`. I nodi eccedenti non hanno prodotti bersaglio. Ogni bersaglio usa una sinistra `A_i` e `L Q` blocchi destri: assegniamo `Q` blocchi a ciascuna delle `L` parole di tipo `i`. Per ciascuna coordinata `k` scriviamo `z_k`. Interpoliamo il polinomio vettoriale `A(z)` di multigrado al più `(q_k−1)_k` i cui valori sui nodi siano `A_i` (zero ai nodi non usati). Per la singola parola `l` di tipo `i`, interpoliamo un vettore `C_(i,l)(v)` dello stesso multigrado sui suoi `Q` blocchi e poniamo

```
B'_(i,l)(z,ε) = C_(i,l)((z−i)/ε).
m = ∑(q_k−1); η = ε^(m+1).
```

Il pezzo destro ha Laurent supportato tra `−m` e `0`. A ciascun nodo di una seconda griglia con `2q_k−1` punti razionali lungo l'asse `k`, applichiamo il packing a sinistra condivisa con parametro `η`, usando `A(z)` e tutti i `B'_(i,l)(z,ε)`. Come in Pass, concateniamo i suoi `u` prodotti nel risultato di una singola chiamata sorgente di larghezza `u`. L'errore bilineare è ancora multiplo di `ε`, perché `η ε^(−m)=ε`. Interpolazione tensoriale dei valori in `z` ricostruisce il prodotto ideale di multigrado al più `(2q_k−2)_k` modulo `ε`; preserva l'errore perché le sue costanti sono razionali, indipendenti da `ε`. Valutando poi in `z=i+εv`, con `v` nella prima griglia, il destro coincide con il blocco assegnato, mentre `A(i+εv)=A_i mod ε`. Concatenazione e rinomina dei `LQ` blocchi completano la costruzione.

La variante riduce quindi `M` prodotti indipendenti di larghezza `LQ` a `β=prod(2q_k−1)` prodotti di larghezza `u`. La versione con una sola dimensione `q_1=M` ha esattamente la stessa larghezza `W=ML` che avrebbe Pass sulla stessa lista, ma usa `2M−1` sorgenti e `η=ε^M`, anziché `2W−1` e `η=ε^W`. Se `M=1` si può usare griglia vuota (`Q=β=1`, `m=0`). Il sistema è definito sui razionali; il pilot su un primo serve solo a verificare la costruzione a parametri piccoli.

## 3. Composizione, grado e asintotica

Il singolo gadget primale di Pass ammette ogni coefficiente di codifica/decodifica con grado Laurent in `[-1,1]` (e il sinistro identico). Più precisamente, al primale solo il decoder ha un polo e al duale solo l'encoder destro. Di conseguenza il packing tensoriale con `d` fattori per lato ha somma dei poli di codifica e decodifica al più `2d`; e per simmetria, anche somma dei gradi massimi al più `2d`. Dopo la riscalatura `η = ε^(m+1)` e il separatore, la somma dei poli dei tre operatori è al più `2d(m+1)+m`; quella dei gradi massimi al più `2d(m+1)+2m`, perché `B'` non ha esponenti positivi e la valutazione finale aumenta il grado della decodifica al più di `2m`. Questi limiti restano validi anche dopo riordino o trasposizione (si scambiano i tre operatori).

Tre ruoli nel Lemma 3.1 di Pass: counts `M^3→β^3`; larghezze in tutti gli assi `LQ→u`; somma dei poli al più `P=3(2d(m+1)+m)` e somma dei gradi massimi al più `H=3(2d(m+1)+2m)`. Due mezzi turni (b poi a) danno

```
R = floor(LQ/u)^2;
K = P+1 = 3(2d+1)(m+1)−2;
C = ceil(β^3 / M^3) · β^3 / M^3;
ρ = 1+3/(c−1).
```

Il fattore `C` è valido, ma razionale: per una ricorrenza intera semplice, pad a `C_int=ceil(β^3 / M^3)^2` stati per ogni stato esistente. Si ottiene contrazione `R`, crescita delle lunghezze al più `ρL_0+1`, e costo asintotico con esponente al più `[log C_int + 6d log ρ]/log R`. La `L_0` qui è la lunghezza polinomiale corrente, non la molteplicità `L`. Più strettamente, ogni mezzo turno ha gruppi esatti `M^3`. Per `N` mezzi turni, con terminale indipendente da `ε`, sostituendo il parametro di ogni mezzo turno con `ε^{K^j}` l'output finale decodificato ha grado al più `H (K^N−1)/(K−1)`. Ciò segue sia dalla somma dei gradi degli operatori composti sia dal lemma di composizione di Pass. Bini richiede al più `1 + f H (K^N−1)/(K−1)` valutazioni per la potenza tensoriale `f`, non la materializzazione di tutte le coordinate annotate.

Scegliamo `d=c^3` e `h=floor((d+1)/(c+2))`, moda di `a_h=comb(d,h)(c+1)^(d−h)`, come mostra il rapporto fra termini consecutivi. Siccome `Σ_h a_h=(c+2)^d`, si ha `(c+2)^{2d}/(d+1)^2 ≤ W=a_h^2 ≤ (c+2)^{2d}`. Dunque `log(W/u)=4c^2+O(c)`, mentre `log M=Θ(c^2 log c)` dalle usuali stime di `comb(d,h)`, e `log W=Θ(c^3 log c)`. La griglia univariata migliora `log K` di un fattore `Θ(c)` rispetto alla ricetta non raggruppata sullo stesso strato. Con `j=c` assi e `q_k=ceil(M^(1/c))` per tutti, si ha `1≤Q/M≤(1+1/(q_k−1))^c=1+o(1)`; il costo `log C_int` è `O(c)` e `log K=Θ(c log c)`, un fattore `Θ(c^2)` in meno rispetto alla ricetta non raggruppata. Il numeratore resta `18c^2+O(c)`, il denominatore `8c^2+O(c)`, quindi `9/4+O(1/c)` come richiesto. Per `N` fissato, la riduzione del limite di `log D` ha lo stesso ordine; per confronti di basi esatte reali vanno contati anche margine di esponente, `N`, coefficienti, rank locale, sparsità e praticità. Non si può inferire un risparmio reale di `Θ(c^2)` sul tempo.

## 4. Falsificabilità e piste successive

La correttezza dipende dalla linearità delle mappe sui blocchi di coefficienti e dal mantenere identiche le sinistre soltanto dentro lo stesso tipo. Non si assume l'additività del rango tensoriale. Una griglia mista o l'uso ponderato di più strati può migliorare la costante. La variabile utile da ottimizzare realmente è il conteggio finito di Bini per un obiettivo prefissato, non l'esponente asintotico già uguale al limite.
