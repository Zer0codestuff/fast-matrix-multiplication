# C-FMM-41 · La guardia per un'unica sorgente è esatta, e si raggiunge senza divisioni

Fissiamo i tipi Full e Mid univariati con sinistro A di lunghezza a, `d=a−1`; le seconde lunghezze bersaglio b_i sono arbitrarie e `s_i=b_i+d`. Una sola sorgente Full con secondo ingresso di lunghezza m può produrre esattamente tutti i bersagli indipendenti sul destro sse

```
m ≥ sum_i s_i − d,          se tutti i bersagli sono Full;
m ≥ sum_i s_i,              se almeno un bersaglio è Mid.
```

Vale sopra ogni campo. La necessità consente anche una precodifica sinistra lineare arbitraria (dello stesso spazio): deve essere invertibile, perché altrimenti una fetta non nulla del bersaglio avrebbe sorgente nulla. C02 dà il primo limite, C37 dà il secondo: a un'unica sorgente δ≥d+gd dopo le riduzioni modulo L(A) con conteggi eterogenei, e `Δ=m+d−sum s_i≥d` se g≥1. Per a=1 entrambi coincidono col conteggio ordinario. La struttura del decoder C36 arriva effettivamente a una direzione polinomiale nel caso misto.

## Identità costruttiva

Ordina prima tutti i Full, dopo tutti i Mid. Fissa gli offset `o_i=Σ_(j<i)s_j` e passa alla sorgente `B(z)=Σ_i z^(o_i) B_i(z)`. Un Full i ha destro lungo b_i e la sua uscita usa tutto `[o_i,o_i+s_i)`. Essendoci d zeri nella sua finestra di input, il suo prodotto finisce prima della prossima finestra. Un Mid i ha destro lungo s_i e legge solo `[o_i+d,o_i+s_i)`. Il suo prodotto può invadere i primi d coefficienti della prossima finestra, ma ogni finestra successiva è Mid e non legge tale prefisso. Questo resta vero se un prodotto passa attraverso più finestre: il totale dell'invasione verso destra è lungo d, quindi tutte le sue componenti su finestre successive hanno indice locale <d. Le finestre di lettura non si contaminano. L'ultimo Full usa b_i invece di s_i posizioni, dando il risparmio d se la lista è tutta Full; l'ultimo Mid usa proprio s_i. L'algoritmo è valido anche sopra anelli con unità e in due anelli di coefficienti distinti purché il prodotto bilineare locale sia distributivo, perché usa solo traslazioni, zeri e lettura.

La versione duale con una sorgente Mid scambia i tipi e addebita d di slack se deve produrre almeno un Full. Per sorgenti eterogenee si possono assegnare gruppi arbitrari indipendentemente, ciascuno con il costo di conversione d solo se cambia tipo. C39 è quindi tagliente nel modello misto: uno slack d può veramente trasferire capacità tra tipi; non è una dimostrazione di tightness nel modello di c sorgenti Full omogenee e lunghezze vincolate simultaneamente.
