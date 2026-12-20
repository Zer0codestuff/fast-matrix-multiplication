# C665 · Ballard decuples 239 e 258 esclusi a rank9 sopra C

**301/306** classi residue certificate. Le cinque non chiuse sono `0,115,119,292,295`. Non è un lower bound globale per MM3, né una formula rank22. Si usa il nuovo scambio di basi di C655: da r slice rank1 effettive e indipendenti, una formula a 9 darebbe un core shiftato a rank≤9−r. Non si presume che la formula di partenza contenesse già quelle dyadi. Tutte le slice note sono controllate direttamente sulle matrici del tensore (C660).

Un core a n×n conciso sui due lati e di rank≤n è forzatamente `M(x)=B diag(λ_i(x)) Cᵗ` con B,C invertibili. Dunque ogni iperpiano fattore del determinante ha un kernel **sinistro e destro comune** nonzero (non basta che ogni singola matrice sia singolare). I due casi sottostanti violano questa proprietà per tutte le scelte degli shift.

## 239, modo 2 (prova corta)
Due slice rank1 indipendenti ⇒ core 4×7×7 di rank≤7. Per i quattro parametri x₀..x₃ e gli shift lineari a,b, C660 ricostruisce

```
x0+x3   -b   0       -a+x3   0       0    -a+x3
0       0    x0       a       0       x0   a
x1+x3   -b   0       x1+x3   0       0    0
0       0    x1      -x1     -x0+x1   x0   x3
x2+x3   -x3  0       0       0       0    0
0       0    -x1+x2   x1+x3   0       0    0
0       0    x1      -x1     -x0+x2   x0   x3
```

La concisione sinistra è universale: usando in ordine le colonne 4,5,2,0 si annulla ogni coordinata di un eventuale kernel comune. Per la destra, perfino imponendo x₀=x₁ non c'è kernel comune: riga 4 forza k₀=k₁=0, la differenza righe 6−3 forza k₄=0, la riga 5 forza k₂=k₃=0, la riga 3 forza k₅=k₆=0 (indici 0). Tuttavia x₀−x₁ divide sempre il determinante (C663), in contraddizione alla rank7. Il controllo C663 ricostruisce anche i kernel proiettati dagli shift.

**Seconda prova 239, modo 1:** tre slice rank1 danno core 4×6×7 rank≤6. La sinistra è concisa per ogni shift. Il kernel destro deve essere contenuto nello span di `e₅,e₆−e₃`. Scrivi (α,β) le coordinate: se α=0, i quattro shift del primo prodotto rank1 sono zero, gli altri liberi; se α≠0, necessariamente α≠β, e i primi due shift vettori in A sono zero tranne `a e₂, −e₃` con a=−α/(α−β)≠0, il terzo libero. Ogni carta ha kernel destro esattamente 1D e dunque core 6×6 rank≤6. C661/C662: quattro entrate normalizzate del commutatore nella prima carta si combinano nella costante 2; una entrata in seconda è a, che non può annullarsi. Le posizioni e i coefficienti sono rigiocati per minori d'aggiunta esatti in C662.

## 258, modo 0
Due slice rank1 indipendenti ⇒ core 5×7×7 rank≤7 in C660. I quozienti a destra/sinistra che annullano le direzioni degli shift mostrano rango7 su entrambe le flattening per qualunque shift. Il determinante ha quattro fattori lineari fissi x₀, x₃, x₁−x₂, L=x₂+x₃+x₄. C663 impone sui due lati i kernel comuni necessari per questi quattro iperpiani: proietta via gli shift per suggerire un piccolo spazio di kernel, poi impone tutti i corrispondenti minori esatti al suo interno, non soltanto un campione.

La base di Gröbner è equivalente a `a=α x₀`, `b=x₄+β L`, `αβ=0` per i due shift. I casi α=β=0 non danno determinante nonzero e sono esclusi dalla concisione saturata. C664 ricalcola il determinante specializzato:
- Se α=0, β≠0, compare il fattore x₃+x₄. Il sistema di kernel sinistro sul relativo piano ha minore 7×7 `−β`.
- Se β=0, α≠0, compare il fattore x₄. Il sistema di kernel sinistro su x₄=0 ha minore 7×7 `−α`.

Nessuno dei due kernel esiste. Quindi rank≥10 e il rank10 originario è dato dai dieci prodotti.

Replays esatti C660/C661/C662/C663/C664. Nessun upload.
