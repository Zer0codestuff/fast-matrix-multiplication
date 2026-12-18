# A14. Tutti i parametri, non più un campione, per cinque supporti a quattro prodotti

Sia k il modo non visto dalla proiezione che usa lo scambio Segre. Sostituiamo la coppia del pivot p con una combinazione non nulla di rango uno delle quattro coppie, di coefficiente γ_p≠0; aggiornati come di consueto i quattro fattori del modo k, la proiezione k conserva il proprio span e la propria indipendenza.

Consideriamo un'altra proiezione, che include il modo k (con fattori a) e un lato del supporto (con fattori b). Sia E lo span pieno delle 313 colonne originarie A⊗B, e D=a_p⊗span(b_j : j nel supporto). Per j≠p, la nuova colonna differisce dalla vecchia di un vettore in D, perché cambia soltanto a_j di un multiplo di a_p. La nuova colonna p appartiene a D ed è non nulla: il suo lato b' è nella span del supporto perché la coppia è un prodotto non nullo nella span delle quattro coppie. Se E∩D è esattamente la retta generata dalla vecchia colonna p, passando al quoziente per D tutte le vecchie colonne non pivot sono indipendenti e restano tali dopo la sostituzione. Anche il nuovo pivot non nullo è allora indipendente con loro. Il criterio non dipende da γ, né dal numero di parametri.

Su 5 supporti ×4 pivot ×2 proiezioni cambiate, i **40** casi soddisfano `rank(E+D)=313+dim(D)−1`, verificato indipendentemente mod **65521 e 65537**. La stima inferiore modulo p è sufficiente; la stima superiore razionale è immediata perché la vecchia colonna pivot sta in E∩D. Il caso con due coordinate libere è coperto allo stesso modo. A13 (minori polinomiali) resta come esplorazione incompleta, non usata.

Questo esclude ogni abbassamento mediante eliminazione successiva di una dipendenza in una qualunque coppia di fattori dopo **uno** scambio Segre con supporto quattro, oltre i vecchi gruppi e per i cinque supporti effettivamente ammissibili. Non esclude un flip ulteriore, il supporto cinque, plus o un nuovo certificato iniziale. Il conteggio dei supporti deriva da Sylvester e dal criterio del nucleo descritti in A12.

Riproduzione dal ramo A:
```sh
python3 -B fmm_a14_exchange_envelope.py ../../../.local/ref/matmul/7x7x9_m313_Q.json FMM-A10-four-segre-313.json new-envelope.json
FMM_PRIME=65537 python3 -B fmm_a14_exchange_envelope.py ../../../.local/ref/matmul/7x7x9_m313_Q.json FMM-A10-four-segre-313.json new-envelope-check.json
```
