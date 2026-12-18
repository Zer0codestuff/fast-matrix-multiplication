# C-FMM-11. Famiglia rettangolare esatta da molteplicità disuguali: gap esplicito

La costruzione esatta C07/C09 funziona anche sbilanciando il numero di coordinate Full e Mid nei tre ruoli. Produce un nuovo profilo costruttivo per questa ricetta, **non** gli esponenti ottimali già descritti da [Vassilevska Williams, Teorema 1](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf). Prova e limite sotto.

## Sei orientazioni e simmetria

Sopprimi le inversioni fisse di indici e usa il supporto comune `i+j+k=s−1`, dove `s=a+b−1`. Nei tre ruoli, le forme Full e Mid corrispondono alle triple di estensioni:

```
ruolo 1, condivide sinistro:   (a,b,s), (a,s,b);
ruolo 2, condivide destro:     (b,a,s), (s,a,b);
ruolo 3, condivide uscita:     (s,b,a), (b,s,a).
```

L'involuzione `a↔b` accoppia Full1↔Full2, Mid1↔Mid3, Mid2↔Full3. Prendendo rispettivamente `x,y,z` copie dei tre accoppiamenti, le molteplicità `(primal,dual)` per ruolo sono `(x,y),(x,z),(z,y)`. Il prodotto trilineare delle sei famiglie resta isomorfo al parametro scambiato. Nella singola famiglia con `(p,q)` fattori primali e duali e `n=p+q`, imponiamo peso Mid uguale al canonico q; C07 resta esatto perché elimina tutti gli errori che abbassano *quel* peso. Il numero di parole dello strato con h minoranze in ciascun lato è

```
W_h = comb(p,h) comb(q,h) (c+1)^(p+q−2h),    u = c^(p+q).
```

Le parole dello strato condividono la molteplicità `(c+1)^(p+q−2h)` per tipo. Si applicano C09 e i tre scambi di ruolo usando rami con fattori e dimensioni eventualmente differenti. Se, per ruolo i, il separatore ha counts Mi,βi e larghezza Ji, un mezzo round ha counts `∏ Mi→∏ βi` (somme dirette con inputs indipendenti) e riduce i tre assi rispettivamente da Ji a ui, dopo la permutazione degli assi. Il padding su due mezzi turni usa `Γ=ceil(∏ βi / ∏ Mi)` e `R_i=floor(J_i/u_i)^2`; si compone esattamente sul rettangolo di dimensioni iniziali `J_i² R_i^k`. La valutazione terminale costa `(a_k+b_k−1)^(2(x+y+z))` moltiplicazioni rettangolari di dimensioni fisse. Si può usare il programma di lunghezze C10 oppure quello simmetrico; il limite seguente dipende solo dal primo ordine `log λ~3/c`.

## Asintotica dello strato

Fissiamo rapporti positivi p:q e mandiamo c a infinito, con `p,q` proporzionali a una scala d che cresce almeno come c³ log c. Il massimo viene da `h=√(pq)/c·(1+O(1/c))` a seguire dal rapporto fra `W_h` e `W_(h−1)`. La stima uniforme in un rapporto p:q fissato `log comb(p,h)=h log(p/h)+h+O(h²/p+log(p+1))` dà

```
log(W_h/u) = (p+q+2√(pq))/c + O((p+q)/c²+log(p+q)).
```

Le perdite della griglia Taylor sono `o(d/c)` scegliendo r come in C09. Ne risultano una contrazione per round con log i proportional a `[(√x+√y)²,(√x+√z)²,(√y+√z)²]` e costi per round nello stesso fattore pari a `3(x+y+z)`. Più precisamente, per x,y,z reali positivi si scalano a interi in modo che i rapporti convergano; dopo i limiti in k,c, si possono leggere formati più piccoli con padding e con slack arbitrariamente piccolo nei tre assi. La regione di upper bound ricavata è

```
ω((√x+√y)²,(√x+√z)²,(√y+√z)²) ≤ 3(x+y+z).
```

Non si afferma uguaglianza; la relazione è omogenea negli esponenti del formato, non nelle sue dimensioni intere.

## Caso (1,k,1), confronto onesto

Ponendo y=z e normalizzando i due lati uguali maggiori, per `0<k≤1` si ha `k=4y/(√x+√y)²`, e

```
ω(1,k,1) ≤ 3 − 3√k + (9/4)k .
```

Il minimo della curva è 2 in `k=4/9`, quindi padding dà anche un cammino esatto e costruttivo a esponente `2+δ` fino a `k=4/9`. La frontiera nota arriva però a `k=1/2` e per `k>1/2` è `1+k+1/(4k)`, inferiore al nostro limite in generale (per esempio al punto k=1/2 il nostro è ≈2.00368 contro 2). La famiglia torna esattamente a `9/4` nel limite quadrato. Questo quantifica la perdita da imporre gli stessi passi di crescita in tutti i ruoli, senza confondere una ricetta di bordo o un record pratico con l'identità esatta descritta qui.

Nemmeno combinare diversi membri di **questa** famiglia mediante prodotti tensoriali e padding migliora la curva simmetrica dimostrata sopra. Scrivi ogni membro con assetto `w=(√x,√y,√z)`, e rappresenta la somma (o combinazione convessa, per continuità) degli esponenti con la matrice di Gram `D=Σ w w^T`, costo `3 tr D`, lati `D_ii+D_jj+2D_ij`. Simmetrizza scambiando 2 e 3, mantenendo entrambi i lati maggiori almeno 1 e il piccolo almeno k. Risultano diagonale `(a,b,b)`, correlazioni `D_23≤b` e `D_12,D_13≤√(ab)`. La matrice di rango uno `(√a,√b,√b)(√a,√b,√b)^T` ha stesso costo e lati almeno altrettanto grandi. Il minimo è quindi `min 3(a+2b)` con `(√a+√b)^2≥1`, `4b≥k`: sostituendo `a=(max(0,1−√b))²`, per 0≤k≤1 il minimo è in `b=max(1/9,k/4)`, e restituisce precisamente 2 fino a k=4/9, poi la curva sopra. È un ostacolo all'ottimizzazione interna ma non esclude un diverso packing, un altro schema di permutazioni, o il metodo noto che arriva a 1/2.
