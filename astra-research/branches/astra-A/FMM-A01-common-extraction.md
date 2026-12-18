# A01. Estrarre lo stesso prodotto da due gruppi, senza campionare i cambi di base

Sia un gruppo di t termini con la medesima direzione A. Dopo aver assorbito i pesi, il suo contributo è a⊗M, con M=B C^T e B,C di t colonne indipendenti. Dato b=Bβ e c=Cγ,
`rank(M−λbc^T)=rank(I−λβγ^T)`. Il rango scende di uno esattamente quando `γ^Tβ≠0` e `λ=1/(γ^Tβ)`. La condizione di appartenenza ai due spazi è anche necessaria per abbassare il rango mediante un prodotto esterno, come si vede includendo b e/o c in basi che estendono i due spazi.

Prendi due gruppi disgiunti dello stesso modo, di direzioni a₀,a₁ diverse. Cerca b nella loro intersezione degli spazi B, c nella loro intersezione degli spazi C. Il prodotto si può estrarre da entrambi se e solo se ciascuna delle due forme bilineari `γ_i^Tβ_i` è non identicamente zero sul prodotto delle intersezioni. Su Q la sufficienza segue perché il prodotto di due polinomi non nulli non è nullo e Q è infinito. In alternativa, si possono trovare esplicitamente b e c scegliendo combinazioni con coefficienti in {0,1,2}: un polinomio di grado al più due in ciascuna coordinata non si annulla su tutto il reticolo. Il nuovo prodotto condiviso è `(λ₀a₀+λ₁a₁)⊗b⊗c`; gli altri termini dei due blocchi si fattorizzano con rango t₀−1 e t₁−1. Risparmio esatto di almeno uno, non richiede un lato ternario o un sollevamento p-adico.

Un sottogruppo singolo riproduce il criterio di unione con prodotto esistente. Su gruppi più grandi il test copre ogni possibile cambio di base, anche se occorrono molti flip elementari; il caso negativo non esclude altri percorsi nella flip graph.

**Implementazione in corso:** prefiltrare le intersezioni con campi finiti solo quando tutte le colonne mantenute hanno rango certificato modulo il primo scelto; verificare i casi rimanenti sulle frazioni. La seconda fase cerca unioni tra diversi modi, usando gruppi disgiunti per non rimuovere o contare due volte lo stesso prodotto.
