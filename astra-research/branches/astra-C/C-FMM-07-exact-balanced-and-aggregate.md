# C-FMM-07. Packing bilanciato esatto e limite della sua versione uniforme

**Risultato:** l'amplificazione bilanciata a sinistro comune è in realtà *esatta*, senza parametro formale. Si può anche iterarla direttamente mantenendo popolazioni uniformi di tutti i tipi. La simmetria necessaria per alternare le due lunghezze non si estende al tensore aggregato. La parte costruttiva esatta qui riporta a C-FMM-05, abbassando ulteriormente il grado, senza nuovo esponente o record. Confrontato con [Pass v1, Lemma 2.7](https://arxiv.org/html/2610.28627v1) e [Pass v2, Lemma 3.2](https://arxiv.org/html/2610.28627v2). Entrambe le versioni arXiv formulano la ricetta per questi gadget modulo il parametro; non abbiamo esaurito altre fonti o rivendicato primato.

## 1. L'errore è strettamente triangolare per numero di Mid

La ricetta primale di Pass computa esattamente il Mid, indipendente da `ε`. Se il suo unico input Mid è zero, la telescopia produce esattamente tutti i Full: per il primo Full si leggono le prime `s` coordinate senza sovrapposizione dall'ultimo; il passo `Z_(j+1)=[0,s)z^(−t)(Z_j−W_j)` restituisce esattamente il successivo. Per linearità nel destro, eventuale errore è quindi solo dal blocco di input Mid ai blocchi di output Full. Si noti che questo usa le formule specifiche di Pass, non la sola esistenza di un packing modulo `ε`.

La dualizzazione trasposta scambia destro e uscita e inverte Full↔Mid nella classificazione dei blocchi. L'unico possibile errore resta perciò da input Mid a output Full (non il viceversa). Questo è valido a `ε=1`; si può ottenere la stessa proprietà sopra ogni campo perché rimangono soltanto operazioni con interi e scarti di coefficienti. Le due convenzioni di esponenti per Mid delle versioni arXiv sono equivalenti per traslazione degli indici.

Il prodotto tensoriale su `2d` variabili ha, su ciascuna posizione, o una componente corretta diagonale sul tipo e sulla copia, o una componente d'errore Mid→Full. Un termine di errore che sopravvive abbassa strettamente il numero totale di Mid. Se sia le variabili d'ingresso non nulle sia le uscite richieste hanno **esattamente** `d` fattori Mid, queste componenti non contribuiscono. Quindi il packing con `u=c^(2d)` sorgenti e tutte le `W=∑_h comb(d,h)^2(c+1)^{2(d−h)}` parole bilanciate, o qualsiasi sottoinsieme, è esatto con `ε=1`. Non contraddice il limite univariato C-FMM-01: nel singolo gadget il canale d'errore non scompare.

L'audit intero `balanced_triangular_audit.py` verifica 3.604 coefficienti univariati (72 errori non nulli, tutti triangolari) e 397.764 coefficienti del prodotto bivariato sul supporto bilanciato, su quattro terne di lunghezze e gadget. Usa le formule del primale, costruisce il duale per trasposizione e inverte la base sinistra conformemente alla convenzione di Pass v1; non usa campionamento o floating point.

## 2. Uniformare la popolazione senza uniformare i tipi

Sia `S_(a,b) = Σ_K T_(a,b,K)` il tensore same-left con tutti i `m=comb(2d,d)` tipi bilanciati, ciascuno una volta, con sinistro comune e variabili destre/uscite separate per tipo. Per un dato tipo sorgente `J`, permutare le variabili manda la precedente costruzione su un bundle con `u` sorgenti di tipo `J`. La molteplicità di un bersaglio `K` è `(c+1)^(2(d−|J\K|))`, indipendente dalla scelta di permutazione. Applicare questa identità per **tutti** i `J` mantiene il sinistro fisico comune (lo si rinomina prima e si rinomina indietro nelle mappe), e ogni tipo bersaglio compare esattamente `W` volte per transitività. Dopo aver riordinato le etichette

```
S_(a,b) ⊗ MM_(1,1,W)   ≤   S_(a,b+t) ⊗ MM_(1,1,u)
```

come restrizione esatta, per `ct≥a+2b−1`. Qui `MM_(1,1,W)` dà una sinistra scalare condivisa e `W` blocchi destri/uscite: non è una somma diretta di tensori con sinistri indipendenti. Col prodotto su tre ruoli `H_(a,b)=S_(a,b)⊗S_(a,b)^(12)⊗S_(a,b)^(13)` ne segue

```
H_(a,b) ⊗ MM_(W,W,W)   ≤   H_(a,b+t) ⊗ MM_(u,u,u).
```

Queste identità si concatenano esattamente quando cresce solo `b`. Non richiedono alcun separatore e per `a=b=1`, `H_(1,1) ≅ MM_(m,m,m)`.

## 3. Barriera: l'aggregato non ha la simmetria a↔b di Pass

Se `a=1`, Full e Mid sono entrambi il prodotto scalare-vettore, dunque `S_(1,b)≅MM_(1,1,m b^(2d))` e `H_(1,b)` è la moltiplicazione quadrata di lato `N=m b^(2d)`. **Ogni** slice di un tensore MM quadrato su una gamba ha rango multiplo di `N`, poiché la slice associata alla matrice `X` ha rango `N rank(X)`.

Per `S_(b,1)`, un tipo ha spazio condiviso `(K^b)^(⊗2d)`, e una slice su quella gamba è un appiattimento della sinistra secondo la bipartizione di tipo. Con `b≥2` prendi la somma di due monomi che differiscono esattamente in due posizioni r,s. Per un tipo che li separa, i due termini hanno in ciascun lato monomi differenti, e il rango risultante è 2; negli altri tipi è 1. Per `d≥2`, il numero `e=2 comb(2d−2,d−1)` di bipartizioni che separano r,s è strettamente tra 0 e `m`. Nei due fattori di ruolo trasposto di `H_(b,1)`, scegli per la gamba sinistra un monomio di un solo tipo. Nel primo caso questa è la gamba destra originale (e nel secondo la gamba di uscita originale); il rango è `b^d` perché per ogni coordinata il fattore banale dà 1 e il fattore non fissato dà b. Prendendo il loro Kronecker con la prima slice, troviamo in `H_(b,1)` una slice di rango `(m+e)b^(2d)` che **non** è multiplo di `N`. Quindi non esiste isomorfismo, neppure con cambiamenti lineari arbitrari delle tre basi. Con le stesse dimensioni, un'eventuale degenerazione reciproca potrebbe richiedere un'analisi di orbite; qui non la escludiamo né affermiamo.

## 4. Conseguenza per il separatore a griglia

Nel C-FMM-05, usare direttamente il packing bilanciato esatto. Non esiste più alcun `η`, nemmeno nei coefficienti degli operatori. Il prodotto ricostruito in `z` è esatto come polinomio su Laurent, e ai nodi finali è esattamente `T_i(A(i+εv),B_i)`. Ha grado effettivo in `ε` al più `m_grid=Σ_k(q_k−1)`; il grado massimo grezzo di decodifica è `2m_grid`, mentre solo l'encoder destro ha polo di ordine `m_grid`. Per un mezzo turno in tre ruoli, si può quindi usare gli upper bound

```
P = 3 m_grid; H = 6 m_grid; K = 1+3m_grid
```

al posto di quelli di C-FMM-05. Quasi tutti i poli del lemma di composizione scompaiono per identità strutturale, non per stima numerica. È sempre necessario gestire l'errore di separazione tra tipi; il §3 dimostra perché il tentativo di ometterlo usando *questo* aggregato è incompleto.
