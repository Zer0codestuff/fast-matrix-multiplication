# C-FMM-192 · Il sottotensore T₁ di Ballard ha rango ciclico esatto 11

Per il seed Ballard S_2fix, §2.4 di https://arxiv.org/abs/1801.00843, sia T₁ la somma delle due cubiche (12),(13) e dei tre orbiti (14)–(16), e T₂ la somma dei quattro altri orbiti, come in Remark 5.5. T₁ ha una decomposizione ciclica 11 ed **esattamente rango ciclico 11** in caratteristica zero (non si conclude il rango ordinario di T₁). T₂ ha border rank esatto 12 dal minore Koszul C188 sul supporto 8D: proiettando il primo modo in 7D si ottiene rango modulare230>11×20. Quindi non è possibile ottenere rank22 abbreviando separatamente T₁ in modo ciclico o T₂ anche senza simmetria; e non si esclude accoppiare o ridividere i due tensori.

## Per il wedge di T₁

Il supporto della forma alternante di T₁ ha dimensione8 e i tre wedge pubblicati hanno esattamente una relazione tra le 9 colonne, che unisce due colonne dei wedge 2,3. Perciò è necessario aver almeno tre orbite in qualunque decomposizione ciclica, e se la lunghezza fosse ≤10 sarebbero precisamente tre orbite e un cubo. Qualunque espressione a tre wedge per la forma alternante ha supporti 3D con una sola relazione lineare tra i nove generatori. La relazione coinvolge o due o tre slot; non può coinvolgerne uno perché le colonne di un singolo wedge sono indipendenti.

- Se la relazione coinvolge i tre slot, il tipo canonico è `a∧(b1∧c1−b3∧c3)+d∧(b2∧c2−b3∧c3)`, con tutte le otto direzioni indipendenti. Le contrazioni di rango2 formano tre **rette proiettive disgiunte**: un covettore che non annulli span(a,d) produce sul blocco delle sei b_i,c_i almeno due bivettori indipendenti, rango≥4. Se annulla a,d, il blocco fuori diagonale ha rango1 esattamente quando il covettore è nonzero su una sola delle coppie b_i,c_i.
- Nel tipo di T₁, la relazione coinvolge due slot, e la forma è somma diretta `a∧β + volume(W3)`, con A5=span(a,B4), B4 supporto del bivettore simplettico β, e W3 il supporto 3D del terzo wedge. Le contrazioni di rango2 sono, in proiettivo, l'unione disgiunta di una P³ (annullatore di W3+a) e di una P² (annullatore di A5). Un covettore attivo sul blocco A5 e su W3 dà rango somma≥4, perciò la separazione è esatta.

I due tipi non sono equivalenti. Inoltre nel secondo tipo la P² canonica individua A5 come il proprio annullatore, e le immagini delle sue contrazioni generano W3. Quindi **la scissione A5⊕W3 è determinata dallo stesso wedge**, indipendentemente da come si dividano i due wedge dentro A5. In una decomposizione a tre orbite, ciascuna orbita è supportata interamente in uno dei due blocchi; non può contribuire componenti miste.

## Il misto richiede almeno due cubi

Usando come basi di A5 e W3 le colonne indipendenti dei wedge pubblicati (routine fmm_ballard_standard_cyclic_two_fixed.py), i due cubi noti hanno coordinate congiunte:

    (0,1,0,1,0 | 0,0,−1)
    (0,1,0,0,−1 | 0,1,0).

Le proiezioni in A5 sono indipendenti, così come quelle in W3. Quindi la componente mista `A5⊗W3⊗W3` di T₁ ha flattening di rango2: è somma di due fattori indipendenti in A5 e due quadrati indipendenti in W3. Un solo cubo avrebbe rango al più1 lì. Le tre orbite non contribuiscono, quindi rank ciclico10 è impossibile. Lascia aperte decomposizioni **non cicliche** in dieci prodotti (rango ordinario 10 oppure 11: C188/C190 danno lower bound10).

Il riconoscimento dalla biquadratica non presuppone che T₁ abbia tutte le simmettrie addizionali ipotizzate nel testo di Ballard. C188 non ha verificato l'azione letterale del grafo §5.3 nelle convenzioni dei nostri array; questo non entra nei bound né nell'argomento sopra.
