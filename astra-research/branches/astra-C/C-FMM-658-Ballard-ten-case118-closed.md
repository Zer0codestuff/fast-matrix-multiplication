# C658 · Ballard decuple 118: esclusione di rango9 sopra C

**299/306** classi residue certificate. Le sette ancora aperte sono `0,115,119,239,258,292,295`. Non è un lower bound globale per MM3, né una formula rank22. Novità metodologica rispetto agli atlanti: le tre slice rank1 danno uno scambio simultaneo di termini e abbassano la ricerca a una famiglia di core quadrati, dove i kernel di iperpiano distinguono anche le degenerazioni. I test su coppie di anchor non bastavano (C645/C648).

## Riduzione iniziale e verifica delle carte

C655 esplicita il solo candidato necessario: sostituendo dopo uno scambio di basi le tre slice rank1 effettive 2,4,6, una formula a 9 darebbe il core M(x,y,z,t) scritto in quella nota, di rango≤6 per qualche terna di shift lineari a,b,c. La concisione a sinistra fallisce solo con a=y,b=t (carta C). In caso contrario, se sinistra e destra sono concise, una formula a rank6 usa basi su entrambi i lati, perciò il determinante si spezza in sei forme lineari. Poiché si annulla identicamente su x=y, esiste un kernel destro **comune** alle slice di quell'iperpiano (se non è conciso a destra, c'è già un kernel globale). Il solve della nota C655 impone `a=x+z0(x−y)` (carta A) o `c=−x−z+z0(x−y)` (B).

Il replay C654 con i commutatori di aggiunta di 9 combinazioni necessarie, C656 ricalcolato dalle equazioni raw, dà:
- A: z0=−1, dunque a=y.
- B: z0=0 oppure a=y,b=t (carta C).

C655 esclude C: quando anche c=−x−z contiene il vero MM 2×2, rango7; in caso contrario la destra è concisa e il suo luogo rank1 genera al più 5 su 6 dimensioni. Esclude anche A∩B nonconcisa a destra (a=y,c=−x−z,b≠t) perché tutto il luogo rank1 della sinistra giace in ℓ₁+ℓ₃+ℓ₅=0. I due solve sono espliciti in C655.

Resta quindi A con a=y,b≠t e c+x+z **non** multiplo di x−y (altrimenti la carta B ridurrebbe a C o ad A∩B); oppure B con c=−x−z,a≠y e a−x **non** multiplo di x−y (altrimenti la carta A imporrebbe a=y). Si può prendere entrambi i lati concisi (in B, il solve del kernel destro globale dà a=y come unica eccezione; in A la dà c=−x−z). Sull'iperpiano x=y, il kernel destro **comune** è dunque una sola retta e la decomposizione hypotetica rank6 ha un solo termine la cui forma si annulla su quell'iperpiano. In A la retta è e₀, in B è (0,0,0,1,1,1); la sinistra comune è la retta di ℓ=(1,1,−1,−1,0,0). Con u=(0,0,0,1,0,1), v=(1,1,0,1,0,0), si verifica `M k=(y−x)u`, `ℓᵗM=(x−y)vᵗ` e `vᵗ k=1`. Di conseguenza il termine è esattamente `(y−x)u vᵗ`, **non** una scelta arbitraria del pezzo rank1.

## Core rank5: ultime due contraddizioni

Sottratto il termine noto, si elimina riga 3 e colonna 0 (A) o 5 (B), indici 0-based. Una formula di rank6 avrebbe lasciato una formula di rank5 concisa su entrambi i lati di questo 5×5; in particolare il determinante è un prodotto di 5 forme e su ogni iperpiano fattore esistono kernel comuni sinistro e destro.

**A.** Il determinante del core è `x y (t−b)(z−t)(c+x+z)`. Sull'iperpiano t=z, le righe 2 e 3 del core costringono le prime due coord del kernel destro a zero; le altre equazioni ne lasciano una retta nonzero soltanto se `c+x+z=μ(t−z)`, μ≠0. Su x=0, data questa relazione, le equazioni del kernel **sinistro** costringono b−t a essere multiplo di x. Allora sull'iperpiano y=0 non c'è un kernel destro comune: riga 3 forza la seconda coordinata a zero, riga 0 (μ nonzero) forza prima e ultima a zero, riga 1 forza entrambe le rimanenti a zero. C657 controlla anche con un minore determinante μ della matrice impilata dei coefficienti.

**B.** Il determinante del core è `x(y−a)(z−t)(b x−y z)`. Per spezzarsi, il quadratico b x−y z deve avere b indipendente da t e precisamente `b=p y+q z−pq x` (condizione di rango≤2 del corrispondente Gram quadratico, equivalentemente fattorizzazione `(p x−z)(y−q x)`). Su x=0, le equazioni di kernel **sinistro** dalla ultima colonna costringono a zero i coefficienti delle righe 1 e4. Le tre colonne restanti impongono gli altri tre coefficienti a zero: se a−y non annulla il piano si legge dalla prima coordinata e poi y,z; se lo annulla, dalla coordinata t (b non contiene t) e poi y,z. C657 rigioca anche un minore costante 1 della matrice impilata.

Entrambi contraddicono il rank5. Quindi gli shift non possono produrre il core rank6 e il decuple 118 non ha rank9. Il rank10 originario è fornito dai dieci prodotti.

Replays principali C654/C656 (commutatori), C657 (determinanti e minori); C642/C647–C651 documentano approcci indipendenti scartati o non conclusivi.
