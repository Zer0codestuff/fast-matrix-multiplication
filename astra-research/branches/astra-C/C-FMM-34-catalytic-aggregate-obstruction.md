# C-FMM-34 · Ostacolo catalitico per gli aggregati bilanciati

Il limite C30/C31 vale anche con **qualsiasi catalizzatore non nullo** se la trasformazione proposta è un isomorfismo, e con **qualsiasi catalizzatore semistabile** se è una degenerazione complessa. Il catalizzatore deve uscire invariato, nelle stesse dimensioni; non si afferma lo stesso per catalizzatori instabili nelle degenerazioni né per tassi asintotici con scarto.

## Lemma di separazione catalitica tramite divisibilità

Sia `H` un tensore con una slice di rango `r0` non divisibile per `N`. Per qualsiasi altro tensore non nullo `S`, `H⊗S` non può essere isomorfo a `MM_N⊗S`, se le dimensioni locali altrimenti combaciano.

Supponiamo un isomorfismo. Riutilizzando **lo stesso** S, non copie indipendenti, lo si applica al primo fattore, poi al secondo e così via:

```
H^⊗k⊗S ≅ MM_N⊗H^⊗(k−1)⊗S ≅ ... ≅ MM_(N^k)⊗S.
```

La gamba fissata in `MM_(N^k)⊗S` è indicizzata da `(i,j,α)`. Per una slice arbitraria e anche entangled fra questi indici, la matrice risultante sui lati B,C è, dopo riordinamento, `I_(N^k)⊗M`: l'indice MM contraente sull'altra coppia è un fattore identità e i coefficienti S e della slice non dipendono da esso. Quindi **ogni** rango è multiplo di `N^k`. Sul lato H scegli la potenza della slice anomala e una slice di S di rango positivo r: si ottiene `r0^k r`. Poiché c'è un primo p con `v_p(r0)<v_p(N)`, per k grande la valutazione di questo rango è strettamente minore di quella di `N^k`. Contraddizione. Il lemma non assume che le slice di S abbiano rango 1, né che S assomigli a una moltiplicazione.

## Degenerazione con catalizzatore semistabile

Prendiamo H e MM_N già a momento zero (come in C30), e un S semistabile per il prodotto SL dei suoi modi. Sia S₀ il rappresentante non nullo dell'unica orbita SL chiusa nella sua chiusura; riscalalo nella posizione bilanciata di Kempf–Ness. Le degenerazioni da `H⊗S` a `H⊗S₀` e da `MM_N⊗S` a `MM_N⊗S₀` usano `I⊗g` nelle gambe, in SL perché g è in SL. Entrambi i limiti sono a momento zero dal prodotto delle marginali e hanno perciò orbita chiusa anche nel gruppo SL **più grande** delle dimensioni locali combinate. Entrambi gli ingressi combinati sono semistabili, perché le loro chiusure contengono questi rappresentanti non nulli a momento zero.

Se ci fosse una degenerazione fra `H⊗S` e `MM_N⊗S` (in qualunque direzione), la loro orbita chiusa sottostante coinciderebbe, a fattore scalare non nullo: si normalizza il determinante con un invariante omogeneo non nullo al punto bersaglio, come in C30, e si usa l'unicità dell'orbita SL chiusa nella chiusura. Ne seguirebbe `H⊗S₀ ≅ MM_N⊗S₀`, impossibile per il lemma applicato allo stesso S₀. Riferimento per chiusura/unicità: [Bürgisser–Doğan–Makam–Walter–Wigderson, Kempf–Ness Thm. 7.1](https://www.math.ias.edu/~avi/PUBLICATIONS/BurgisserDoMaWaWi_2024.pdf#page=39).

Applicato alle slice già certificate di C31, questo separa la moltiplicazione dal tensore aggregato per qualsiasi famiglia con più di un tipo orientato, perfino aggiungendo un catalizzatore ignoto ma semistabile. Una ripetizione del catalizzatore indipendente a ogni passo o un uso con perdita resta fuori dalla prova.
