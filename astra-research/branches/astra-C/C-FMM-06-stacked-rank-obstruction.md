# C-FMM-06. Limite quantitativo contro l'omogeneizzazione same-left, anche in degenerazione

Estende C-FMM-03 alle trasformazioni destre/uscita arbitrarie che possono mescolare molte copie e usare un parametro di degenerazione. L'ostacolo è un rango ordinario di matrici impilate, non un'asserzione di additività del rango tensoriale. I ruoli e la coordinatizzazione del sinistro devono rimanere **identici** fra sorgenti e bersagli.

## Lemma del rango impilato

Sia `s=a+b−1`, `q=s/b`, `n=2d`, e scriviamo `T_J` per la parola Full/Mid con insieme delle posizioni Mid `J`. Per `K⊂[n]` fissato, poniamo nella posizione `i∈K` tutti i monomi `1,z,…,z^(a−1)` e nelle altre posizioni la sola scelta `1`; usiamo il prodotto cartesiano per produrre una lista fissa `U_K` di sinistre decomponibili. Affianchiamo verticalmente le matrici delle slice `A∈U_K`, mantenendo in comune lo stesso vettore di input destro tra tutte le slice.

Per Full la singola slice `A=1` è iniettiva; impilare le altre non aumenta il rango oltre `b`. Per Mid la `h`-esima slice è la proiezione sui coefficienti negli indici `[a−1−h,s−1−h]`, `h=0,…,a−1`, la cui unione è `[0,s−1]`. L'impilamento ha quindi rango `s` se la posizione è in `K`, e `b` altrimenti. Permutando le righe, la matrice impilata di `T_J` per l'intero prodotto cartesiano è il prodotto di Kronecker degli impilamenti locali. Ne segue

```
rank stack(T_J,U_K) = b^n q^|J∩K|.
```

Sia `S` una lista same-left di copie `T_J`, con molteplicità `w_J`, e sia `T` una lista same-left di `z` copie omogenee `T_K`. Supponiamo decomposizione same-left `T=lim_(ε→0) D_ε S E_ε`, dove `E_ε,D_ε` possono mixare liberamente input destro e uscita tra repliche e il limite è coefficientwise su serie di Laurent regolari dopo il prodotto. Si ha `stack(DSE,U_K)=(I⊗D) stack(S,U_K) E`. Le minori mostrano che il rango non aumenta al limite; la somma diretta delle sorgenti ha rango uguale alla somma dei ranghi impilati. Perciò

```
z ≤ ∑_J w_J q^(−|K\J|).
```

Il passaggio vale esatto e modulo `ε`, sopra ogni campo (le monomiali non richiedono un campo grande). Basta lo stesso sinistro per tutte le copie; l'ostacolo non riguarda l'interpolazione indipendente del C-FMM-05 né un cambiamento sinistro distinto per copia.

## Valutazione esatta per gli strati di Pass

Consideriamo l'intera lista bilanciata del [Lemma 2.6 di Pass](https://arxiv.org/html/2610.28627v1). Sia `f=c+1`. Nella prima metà, molteplicità locali `F=f,G=1` per Full e Mid; nella seconda `F=1,G=f`. Con `|K|=d`, la somma a destra del limite è

```
[x^d] ∏_(i=1)^(2d) ( F_i · q^(−1_(i∈K)) + G_i x ).
```

Si massimizza in `K={d+1,…,2d}`. Infatti, scambiare un indice selezionato dalla prima metà con uno non selezionato dalla seconda trasforma i due fattori da `(f/q+x)(1+f x)` a `(f+x)(1/q+f x)`, la cui differenza è `(1−1/q)(f²−1)x≥0`. Gli altri fattori hanno coefficienti non negativi. Nella scelta ottima, esattamente `h` Mid nella prima metà significano `h` posizioni Mid mancanti nella seconda, dunque

```
z ≤ ∑_(h=0)^d comb(d,h)^2 f^(2(d−h)) q^(−h)
  ≤ (f+q^(−1/2))^(2d).
```

Conservare invece la varietà di tipi permette `W=∑_h comb(d,h)^2 f^(2(d−h))` e `W≥(f+1)^(2d)/(d+1)`. Anche il limite superiore esatto precedente è entro un fattore `d+1` di `(f+q^(−1/2))^(2d)`, per Cauchy–Schwarz. Forzare un tipo solo con sinistro veramente comune perde pertanto nella *migliore capacità consentita dal bound* `2d log((f+1)/(f+q^(−1/2)))+O(log d)` sulla scala logaritmica. Per `a=b→∞` (quindi `q→2`), `d=c^3` e `c→∞`, corrisponde al `((1−1/√2)/2)≈14.64%` del guadagno caratteristico `log(W/c^(2d))≈4d/c`. Non implica che la capacità residua sia raggiungibile, e non fissa l'esponente di metodi che non preservano il sinistro.

**Audit:** le espressioni sono razionali prima dell'ultima maggiorazione. `grouped_grid_audit.py` enumera a taglia piccola tutti i `J,K`, confronta la somma esatta con la formula canonica e verifica che la massimizzazione sia globale. Per `a=1`, `q=1` e l'ostacolo scompare come deve: Full e Mid coincidono.
