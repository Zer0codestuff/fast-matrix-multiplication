# C-FMM-36 · Guardia univariata rafforzata: il decoder deve contenere due volte il difetto

Considera la stessa A comune di grado a−1 in tutte le c moltiplicazioni sorgenti, tutte Full con destro di lunghezza `b+T`. I bersagli sono f Full da lunghezza b e g Mid (g≥1), con destri indipendenti. Poni `s=a+b−1`. Per una restrizione **esatta** con encoder/decoder lineari fissi, necessariamente

```
c(s+T) ≥ (f+g)s + a−1 .
```

In particolare per **c+1 Full e un Mid**, `cT≥2s+a−1`, più forte della guardia `cT≥2s` di C01. La nuova ipotesi è che tutte le sorgenti usino la stessa A (o sue sostituzioni affini di z a coefficiente invertibile, come sotto); il lemma C01 originale non imponeva questa condizione.

## Lemma elementare di valutazione

Sia `K⊂F[z]^c` uno spazio di dimensione δ di vettori di polinomi. Imporre a tutte le componenti di annullarsi in `d` radici generiche indipendenti lascia dimensione al più `max(δ−d,0)`. Dopo j radici, se il kernel corrente è non nullo, una componente non nulla di uno dei vettori, polinomiale nel nuovo argomento sopra il campo delle j radici precedenti, non può annullarsi identicamente nella radice trascendente successiva. Dunque la dimensione cala di almeno uno finché possibile. La dimostrazione su estensione puramente trascendente vale anche se F è finito.

## Applicazione al decoder

Sia K il kernel fisso del decoder; per concisione sul lato delle uscite la sua dimensione è `δ=c(s+T)−(fs+gb)`. Come in C01, l'encoder destro è iniettivo (altrimenti un nonzero input bersaglio si annullerebbe per ogni A); per A generica la moltiplicazione sorgente è iniettiva su quel lato. Il kernel dell'output bersaglio ha dimensione `g(a−1)`, e prima del decoder si immerge in `K ∩ (A·F[z])^c`. Prendiamo A monico con `d=a−1` radici trascendenti indipendenti: appartenenza ad `(A·F[z])^c` significa annullarsi simultaneamente in quelle radici. Il lemma implica `g(a−1)≤δ−(a−1)` quando `a>1`. Sostituire δ dà il limite. Per a=1 si recupera subito il conteggio dimensionale.

La stessa dimostrazione funziona se nella sorgente i si usa `A(α_i z+β_i)` con `α_i≠0` (anche moltiplicata per un fattore fisso): il lemma valuta la componente i in `(r−β_i)/α_i` per la medesima radice generica r, che rimane trascendente. Non si generalizza automaticamente a precodifiche lineari arbitrarie che facciano sparire la dipendenza da A in alcune componenti, o a sorgenti Mid.

## La costruzione con finestra sicura quasi raggiunge la guardia

La variante a un blocco di C32 legge il prodotto AQ interamente nella finestra `[s,cT)`, con lunghezza `a+s−1`. La guardia di spazio per questa finestra è proprio `cT≥2s+a−1`. Restano il vincolo `T≥a−1` (il Mid intero deve entrare nella sorgente) e l'allineamento agli start ammessi `[jT,jT+T−a+1]`. L'ultimo può costare al massimo `max(a−2,0)` posizioni addizionali al di sopra di `2s+a−1`; infatti i buchi fra intervalli di start hanno quella lunghezza. In regime `a≪b/c` lo schema esatto raggiunge quindi la scala e la costante di primo ordine della guardia necessaria, mentre in regione bilanciata i termini addizionali spiegano perché non è un acceleratore della stessa famiglia asintotica. Non è un lower bound per qualunque algoritmo FMM.

## Raffinamento: al limite il decoder ha una sola direzione polinomiale

Per `a≥2` e **letteralmente la stessa A** su tutte le sorgenti, sia `r` il rango su `F(z)` dello spazio K del decoder (`r=dim_F(z) span_F(z) K`). La prima valutazione generica ha rango esattamente r; le `a−2` valutazioni successive aumentano di almeno uno finché il kernel non è nullo. Perciò in presenza dei g kernel Mid

```
δ ≥ g(a−1)+(a−1)+r−1.
```

Inoltre tutti i destri dei g Mid occupano necessariamente direzioni in `W=span_F(z) K`: se x è nel kernel di un Mid per una A non nulla, l'identità esatta impone `A·Enc(x)∈K`, quindi `Enc(x)∈W`. Questi kernel, al variare di A, generano **tutto** l'ingresso Mid. Infatti, scegliendo `A=z^(a−1)+α z^(a−2)` e scrivendo i coefficienti B, le equazioni Mid diventano `B_j+α B_(j+1)=0` per `j=0,…,b−1`: il vettore geometrico al variare di α genera le prime b+1 entrate, e le entrate successive sono libere. Funziona su un'estensione infinita e quindi per il bound di dimensione su ogni campo.

Uno spazio polinomiale vettoriale di rango r su `F(z)` si inietta in r delle sue coordinate componenti scegliendo una minore non nulla; intersecato con vettori di grado `< b+T` ha dimensione ≤`r(b+T)` su F. L'encoder è iniettivo, dunque `g s≤r(b+T)`. Ne segue la guardia ulteriormente rafforzata

```
c(s+T) ≥ (f+g)s + (a−1) + ceil(g s/(b+T))−1.
```

Se si tocca il limite meno forte `c(s+T)=(f+g)s+a−1`, allora r=1 e `b+T≥g s`. In particolare, per un solo Mid, **`T≥a−1` è necessario al limite**: il decoder può usare soltanto una direzione polinomiale comune e serve capacità per ospitarvi tutto il Mid. La variante C32 a blocco intero soddisfa proprio questo vincolo. Il raffinamento di rango non è affermato quando le sorgenti usano riparametrizzazioni differenti di A.
