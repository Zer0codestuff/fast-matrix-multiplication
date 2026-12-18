# C-FMM-03. Parole bilanciate Full/Mid non sono identificabili a sinistro fissato

Nel Lemma 2.7 di [Pass](https://arxiv.org/abs/2610.28627) le copie bilanciate diventano isomorfe rinominando le variabili, ma tali rinomine possono cambiare il primo ingresso di ciascuna copia. Si potrebbe sperare di rendere uniformi tutti i tipi permutando o trasformando **soltanto** ingresso destro e uscita, evitando l'interpolazione che toglie il vincolo same-left. Il seguente ostacolo esclude questa scorciatoia anche con trasformazioni invertibili arbitrarie, non soltanto permutazioni di coefficienti.

Sia `T_w` una parola orientata di fattori Full/Mid in variabili disgiunte, tutti di lunghezza sinistra `a≥2` e lunghezza destra corta `b≥1`. Consideriamo il kernel destro di `T_w` al sinistro decomponibile `A_1⊗⋯⊗A_d`, con tutti gli `A_j≠0`. Per il prodotto tensoriale di mappe lineari si ha

```
ker(⊗_j L_j) = ∑_j V_1 ⊗ ⋯ ⊗ ker L_j ⊗ ⋯ ⊗ V_d.
```

Nel fattore Full la mappa è sempre iniettiva; quindi, fissati tutti gli altri `A_j`, il kernel destro complessivo **non dipende** da `A_i` se il tipo alla posizione `i` è Full. Se la posizione è Mid, il kernel dipende da `A_i`: con `A_i=1` oppure `A_i=z^(a−1)`, si estraggono rispettivamente due finestre **diverse** di `b` coefficienti di `Q`; i kernel sono distinti. Per vedere che restano distinti dopo tensorizzazione, scegliere per tutti gli altri fattori vettori a immagine non nulla, e per il fattore i un vettore nel primo kernel ma non nell'altro.

Una equivalenza destro/uscita che mantiene identico il lato sinistro trasformerebbe tutti questi kernel da uno stesso isomorfismo del destro. Di conseguenza conserverebbe, per ogni i, la proprietà che il kernel dipenda o no da `A_i`. **Due parole diverse non sono equivalenti a sinistro identico**, anche quando hanno lo stesso numero di Full e Mid e la stessa dimensione complessiva. Una trasformazione invertibile *comune* al sinistro non aiuta, perché si può annullarla in entrambe le rappresentazioni. L'argomento vale sopra ogni campo e non usa un giudizio di rango asintotico.

Conseguenza limitata: non si può eliminare il costo di rompere lo sharing nel Teorema 2.9 trattando i prodotti bilanciati per "lo stesso output" tramite sole ricodifiche destre. Si può scegliere un solo ordine di tipi, ma nel gadget con `f=c+1` Full e `g=1` Mid il numero più grande di lettere di un tipo è soltanto `f`, non `f+g`: ogni metà del tensore perde compressione da `(c+2)/c` a `(c+1)/c`. Non si escludono una nuova trasformazione con codifica incrociata di più bersagli, un nuovo interpolatore o primitive differenti.
