# C-FMM-38 · Guardia esatta a divisori mobili: nel bilanciato ulteriore 1/2 del grado

Per tutte le precodifiche lineari sinistre, anche singolari, nelle ipotesi Full-sorgente di C37, scrivi `d=a−1≥1`, `s=a+b−1`, `m=b+T`, `Δ=c(s+T)−(f+g)s`. Indica con `h_i` il grado del gcd omogeneo di tutti i polinomi in im L_i; `H=Σh_i`, `h=max_i h_i`. Contiamo fonti non nulle. Oltre a C37 abbiamo

```
se h=d:  Δ ≥ H ≥ d;
se h<d:  Δ ≥ H + ceil(g d / ceil(m/(d−h))).
```

Con f=c+1,g=1 e a=b, nel regime bilanciato `m=a+T≤5(a−1)/3`, segue per **tutte** le precodifiche

```
Δ ≥ ceil((a−1)/2),
cT ≥ 4a−2 + ceil((a−1)/2).
```

Il vincolo C37 incondizionato aveva solo ceil(a/3)−1 di extra. La parte invertibile di C37 dà ancora l'extra maggiore a−1. Nessuna pretesa di ottimalità per le singolari o di lower bound per sorgenti Mid o per ω.

## Lemma del rango a divisori mobili

Sia U uno spazio di forme binarie omogenee di grado D≥1 e con gcd 1. Sia V uno spazio di forme omogenee di grado n−1. La riduzione (quoziente lineare per le forme divisibili) modulo un P generico in U ha rango almeno

```
ceil(dim V / ceil(n/D)).
```

Scegli forme P,Q indipendenti in U senza radici comuni. Esistono sopra un campo infinito/algebricamente chiuso: scegli P≠0; a ognuna delle sue finitissime radici proiettive esiste una forma in U non nulla in quella radice, quindi l'unione degli iperpiani da evitare per Q è propria. Scegli k=ceil(n/D) membri distinti generici della matita, tutti coprimi a coppie (un comune fattore dividerebbe P e Q). L'intersezione dei relativi kernel su V è zero, poiché una forma non nulla di grado n−1 non è divisibile per kD≥n. Ogni riduzione della matita ha rango al più quello del generico in U, per semicontinuità del rango; lo si può vedere scegliendo una carta in cui la riduzione è il resto ordinario con coefficiente direttivo invertibile. Quindi dim V≤k rank_generico. Estendere il campo non cambia i ranghi iniziali.

## Applicazione dopo rimozione dei fattori fissi

Dividi ogni prodotto sorgente per il proprio gcd fisso (riscalatura lineare del decoder). L'uscita geometrica utile della fonte i ha ora dimensione `n_i=m+d_i`, `d_i=d−h_i`. Il kernel del decoder ristretto ha dimensione `δ'=Δ−H+gd`, e il suo sottospazio divisibile simultaneamente dai fattori mobili L_i(A)/gcd deve contenere almeno gd dimensioni, perché nessuna fonte non nulla perde iniettività ai valori generici di A. In particolare Δ≥H sempre, da cui il caso h=d.

Per h<d tutte le fonti effettive hanno d_i≥1. Usa la filtrazione C37 sui blocchi di questo K. Dato il profilo v_i dei pezzi proiettati, il rango di riduzione globale è almeno

```
sum_i ceil(v_i / ceil(n_i/d_i))
  ≥ δ' / (1 + ceil(m/(d−h))).
```

Poiché tale rango è al più Δ−H, isolare Δ−H dà la formula.

## Specializzazione numerica

Sia `g=1`, `m≤5d/3`. Se `k=ceil(m/(d−h))≤2`, la formula dà subito Δ≥ceil(d/2). Se k≥3, nient'altro che la definizione di k implica `h>d−m/(k−1)`. Per k≥3,

```
(5/3)/(k−1) ≤ 1/2 + 1/k
```

(con uguaglianza solo k=3), quindi

```
Δ ≥ h + d/k > d − m/(k−1) + d/k ≥ d/2.
```

Questa parte non richiede a=b; il caso bilanciato serve soltanto a riportare cT nella forma 4a−2+Δ. Al crescere di c con T=O(a/c), la condizione m≤5d/3 vale per a=b moderatamente grande.

**Tightness locale e audit.** Il lemma del divisore mobile in generale non migliora la soglia k=3 per mera dimensione: nel deomogeneizzato prendi U=span{1,z^D}, n=2D+h+1, 0≤h<D, e V=span{z^(j+kD): 0≤j≤h, 0≤k≤2}. Modulo z^D−t restano esattamente h+1 direzioni rispetto a dim V=3(h+1). Questo non costituisce un packing e non prova tightness del bound globale. Audit riproducibile `python3 fmm_precoded_guard_audit.py`: 540 casi locali (143 a uguaglianza), 200 filtrazioni globali mod 1009 con parametri correlati (32 a uguaglianza), 4.404.511 confronti interi (13.234 a uguaglianza); output `C-FMM-38-moving-divisor-audit.json`.
