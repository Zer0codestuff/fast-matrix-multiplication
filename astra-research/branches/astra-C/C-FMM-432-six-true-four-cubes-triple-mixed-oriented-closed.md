# C432 · Nodo misto doppio: chiusura del caso orientato

Completa C431. Assumi z=λb+μe∈O₂, rank H₁=3, un riuso da ciascuna S₂/β₃. Rimane A=β₁−Q₂−Q₃=H₁+R con W comune di dim3 dentro A_L∩A_R. Indico con apice * la restrizione alla stella S=⟨E12,E21,E13,E31⟩, con O=⟨a,c⟩, I=⟨b,d⟩ sul duale di S. In **tutti** i casi Q₂*,Q₃* hanno sinistra in I, poiché l₂∈⟨b,e⟩ e l₃∈⟨d,f⟩. Se si mostra che la gamba sinistra di R* appartiene a I (anche se R*=0), segue la contraddizione: H₁*=β₁*−Q₂*−Q₃*−R* ha supporto destro che contiene I, dalla restrizione alle due righe a,c; il suo supporto sinistro proietta su tutto O modulo I dallo stesso blocco β₁. Ma i due supporti sono contenuti nella stessa proiezione W* di dimensione al più 3, che allora dovrebbe contenere I e proiettarsi su O.

## Se manca e da entrambi i supporti A_L,A_R

C431 dà l₂=b e r₃=c. Scrivi S₂=b⊗u+e⊗v, con u=a−κλz,v=f−κμz. La coppia Q₂ ha le gambe della coppia `b⊗(u+t v)`, e l'altra di S₂ ha le gambe di `(e−t b)⊗v`, a scala: si ricava confrontando la riga e nella decomposizione di S₂. La seconda ha entrambe le forme proiettate sulla stella multiple di b. La coppia non scelta di β₃ ha gamba sinistra f, dal confronto nella colonna e, e muore nella slice E23 ristretta alla stella (f non vede nessuno dei tre argomenti). Le coppie scelte ignorano e su entrambe le gambe quindi contribuiscono solo con Q₂*,Q₃* per valutazione della terza gamba. R ignora e su entrambe le gambe. La tripla e il suo cubo muoiono, W non vede e, e il cubico z³ è multiplo di b⊗b su questa slice. Elimina riga e colonna b. Restano solo un multiplo di d⊗c da Q₃* e un multiplo di R* proiettato. Il bersaglio è d⊗a, indipendente da d⊗c; dunque la proiezione sinistra di R* modulo b è la retta d. In particolare R* è sostenuta a sinistra in I.

## Se manca f da entrambi

Ora l₃=d e r₂ è la retta u=a−κλz (il coefficiente di f in r₂ è zero). La formula alternativa di S₂, con coppia scelta avente le gambe di `(b+t e)⊗u`, dà l'altra di gambe `e⊗(v−tu)`. Essa muore nella slice E32 ristretta a S, perché il suo lato e si annulla sui tre argomenti. La coppia non scelta di β₃ ha gamba destra e, dal fatto che la scelta ha gamba sinistra d. Anch'essa muore. Le coppie selezionate e R non vedono f nelle gambe, le nonordinarie muoiono perché W e z non lo vedono. Il bersaglio b⊗c sta nel supporto sinistro I e non può venire dalle sole Q₂*,Q₃*: Q₂*∈b⊗⟨a,b⟩, Q₃*∈d⊗⟨c⟩. Dunque la gamba sinistra di R* è in I.

## Se lo zero comune non avviene

Da C431, l₂=b,l₃=d e A_L è la stella. W⊂A_L e ogni colonna di H₁ su un arco fuori stella è zero. Almeno una colonna di A su un arco fuori stella è nonzero, perché A_R non è contenuto nella stella. Questa colonna è combinazione di b,d, poiché β₁ non ha quelle colonne e Q₂/Q₃ hanno riga b,d. È anche colonna di R rank1, forzandone la gamba sinistra nella stessa I.

Si conclude la contraddizione con il blocco β₁; per trasposizione anche z∈I₂ è escluso. In C427 restano solo z fuori da O₂ e I₂, quindi rank S₂=3, con o senza una coppia condivisa con β₃.
