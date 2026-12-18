# C-FMM-44 · Anche sommare canali di shift non basta se ogni ciclo corretto è normalizzato

Estende C43 dal singolo canale a una **somma con cancellazioni arbitrarie fra canali**, ma con una condizione precisa: ogni canale colloca tutti i cicli esterni corretti sull'iperpiano additivo e normalizza la loro ampiezza a una costante (eventualmente diversa da canale a canale). Le collisioni possono essere completamente diverse in ogni canale. Questa ostruzione non è per somme di restrizioni monomiali arbitrarie, per vettori di codifica non monomiali, né per STPP.

## Riallineamento ciclico

Per una forma trilineare sui gruppi di variabili `X_(i,k), Y_(k,j), Z_(j,i)`, forma la matrice Q con righe t=(i,j,k), colonne t'=(i',j',k'), alla cui entrata metti il coefficiente di

```
                 X_(i,k') Y_(k,j') Z_(j,i').
```

Per MM_(I,J,K) questa matrice è l'identità di ordine N=|I||J||K|. L'operazione Q è un riordino lineare dei coefficienti, **non** un flattening tensoriale ordinario: non implica che ogni prodotto scalare abbia rango 1 in Q.

Un canale additivo monomiale in `X+Y+Z` che ammette tutti i cicli corretti ha, come in C43, offset `α_i−β_k`, `β_k−γ_j`, `γ_j−α_i` a meno di costanti. Il suo supporto dentro Q è quindi precisamente l'equivalenza

```
                  χ(t)=χ(t'),  χ(i,j,k)=α_i+β_k+γ_j.
```

Le classi χ sono al più |X+Y+Z|. Siano a_(ik),b_(kj),c_(ji) gli scalari di codifica. Se `a_(ik)b_(kj)c_(ji)=λ≠0` per ogni ciclo corretto, le stesse sottrazioni C43 nel gruppo moltiplicativo (ossia divisioni) danno fattori di potenziale e

```
Q(t,t') = λ g(t)/g(t') · 1_(χ(t)=χ(t')).
```

È una similitudine diagonale di blocchi di tutti-uno, quindi il rango di Q è il numero di classi. La stessa conclusione vale se le ampiezze corrette sono separabili come `p_i q_j r_k`: si normalizza assorbendo fattori di riga/colonna. Vale anche per canali supportati soltanto su un *brick cartesiano* I_0×J_0×K_0 (zero sulle variabili esterne; Q viene estesa a zeri).

## Conseguenza

Per una somma di tali canali, anche con cancellazioni globali delle cuciture,

```
         |I||J||K| = rank I ≤ Σ_canali rank Q ≤ Σ_canali |X+Y+Z|.
```

Vale anche se la somma è presa in limite con coefficienti Laurent e singoli canali corretti/normalizzati sulle serie formali: l'ultimo confronto segue dalla semicontinuità del rango ordinario di Q. Vale indipendentemente da come sono allineate fra loro le classi di collisione. Per sorgenti di convoluzione di gruppo abeliano, la misura a destra è al più la somma degli ordini dei gruppi; non si risparmia il volume cubico nel modello normalizzato.

## Contatore per uscire dal modello

Senza normalizzare gli scalari a,b,c, Q è la matrice `A⊗B⊗C` a meno di permutazioni di righe/colonne, mascherata per isolare i blocchi χ. La restrizione a ciascun blocco ha rango al più `rank(A)rank(B)rank(C)`. Perciò più in generale

```
N ≤ Σ_canali (# classi χ) rank(A) rank(B) rank(C).
```

Questo identifica dov'è possibile aggirare la barriera: le ampiezze corrette devono dipendere in modo non separabile da coppie di indici, oppure va abbandonato il supporto monomiale / l'ammissione in ogni canale del brick intero. Non si può dimostrare un risparmio basandosi unicamente su una diversa geometria additiva, fasi monomiali di potenziale o correzione di cuciture fra canali tutti uniformi. Non è assunta additività del rango tensoriale.

## Caso guida: riduzione modulo N³−1

Per I=J=K={0,1}, potenziali 1,2,4, ridurre la chiave modulo 7 produce una sola classe di collisione doppia: (0,0,0) e (1,1,1). Le due entrate fuori diagonale di quel blocco corrispondono ai due monomi spurii dei cicli alternati 01 e 10. C43 li rende inseparabili da una degenerazione monomiale di un singolo canale. C44 mostra che una combinazione di canali normalizzati non può battere in generale la somma volumetrica 8. Questo non contraddice Strassen: le sue codifiche non sono di questo tipo.
