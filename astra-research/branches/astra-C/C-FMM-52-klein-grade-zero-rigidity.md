# C-FMM-52 · Cambiare firma vicino a Laderman non basta se il blocco Strassen rimane minimo

Estende C49 al modello Klein denso con 22 termini. Supponiamo che **tutte le orbite libere proiettino non nulle al blocco (0,0,0)** e che il numero di proiettati non nulli in quel blocco sia esattamente **7**. Allora sono impossibili anche tutte le firme con **3 o 4 orbite libere**. C50 già esclude 1 o 5 libere senza queste ipotesi. La prova non copre il caso con 2 libere, con alcune libere spente sul blocco zero, o con almeno 8 proiettati su quel blocco: sono le alternative concrete ancora da provare.

## Quattro pattern responsivi per ogni grado a

Si conservano le 3 equazioni pure C49 (un grado 0 e due a), di cui una vera e due nulle, e il pattern misto con grado scalare a (accoppiamento di rango 2 sui due lati vettoriali di gradi diversi da a). Chiamiamo questi i quattro **pattern responsivi a**. I tre insiemi sono disgiunti: i misti corrispondono ai tre stati con due vertici dispari.

I semi con proiezione grado0 in un dato a sono le u libere più j_a semi in orbita di taglia 2 il cui sottogruppo ammette a, cioè `r_a=u+j_a`. I fissi grado0 non compaiono nei quattro pattern. Eventuali altre orbite sono **addizioni off-0**. Un'addizione può contribuire al più un termine semplice a ogni singolo pattern responsivo.

Per r_a≤4 sono necessarie **almeno 6−r_a addizioni di termini tra i quattro pattern**, contate con molteplicità. Per dimostrarlo, indichiamo con h le aggiunte nel pattern vero puro (rango 4), con z1,z2 quelle nei due zeri puri e con c quelle nel misto (rango 2). Necessariamente h≥4−r_a. Se `h+z1+z2+c≤5−r_a`, restano soltanto i casi seguenti. In ogni seed accoppiato al grado0 poniamo c_s la coordinata scalare nel grado a (distinta dal contatore c). Il pattern misto richiede almeno `2−c` semi con c_s≠0. Per r_a≤4, le colonne Strassen su ciascun fattore hanno kernel di dimensione al più 1, e due colonne distinte sono indipendenti (C49). Se un'equazione omogenea non è perturbata, tutte le componenti di quel fattore sui semi c_s≠0 sono in una direzione comune; se sono soltanto uno o due semi devono essere zero.

- `h=5−r_a`: c=z1=z2=0 e almeno due semi scalari. Se due, le componenti vettoriali di entrambi si azzerano; se tre o più, i loro prodotti vettoriali generano una sola direzione. In entrambi i casi, anche con h aggiunte, il rango puro è al più 3.
- `h=4−r_a`: rimane un solo posto. Se c=1, basta un seme scalare, ma le equazioni non perturbate fanno comunque perdere almeno una direzione nei contributi originali. Se uno zero puro è perturbato, occorrono due semi scalari; se sono due, l'altro zero li spegne in un fattore; se sono almeno tre, nell'altro zero restano allineati in un fattore, quindi insieme aggiungono al più due direzioni. Ancora rango≤3.

Nel caso r_a=3 e **esattamente tre** aggiunte, con h=1 forzato dal contesto, c non può essere 1: rimarrebbe un solo zero perturbato, un solo seme scalare richiesto e l'altro zero omogeneo spegne i termini scalari se sono uno o due; se sono tre l'allineamento permette al più due direzioni, quindi con h=1 il rango è ≤3. Allora con h=1 e tre aggiunte c è 0 o 2.

## Capacità delle addizioni off-0

Un fisso off-0 copre al più un responsivo. Un'orbita di taglia 2 off-0 ne copre al più tre in totale e **al più due dello stesso grado**:
- se il coset contiene (0,0,0) ma il termine lì è zero, almeno un vettore grado0 è assente, quindi copre al più due dei tre pattern puri di un solo grado;
- altrimenti è un bordo del cubo non incidente al peso0. Un bordo fra peso1 e peso2 può coprire al più tre responsivi: un vero puro (h), un misto (c) in un grado **diverso** (vertice singolo dispari e carattere della retta del vertice pari nel doppio, rispettivamente), e uno zero puro. Un bordo fra peso2 e peso3 può coprirne pure tre, ma senza h: un misto e due zeri puri. In entrambi i casi al più due rispondono allo stesso grado, come certifica la tabella di parità.

Indichiamo con ℓ la somma j_a dei semi taglia 2 che contribuiscono al blocco 0. I semi taglia1 attivi sul blocco 0 sono `7−u−ℓ`. Il costo totale disponibile per i semi off-0 è `L=22−4u−(2ℓ+7−u−ℓ)=15−3u−ℓ`; la loro capacità responsiva è al più `3 floor(L/2)+(L mod 2)`.

## u=4

Allora L=3−ℓ e i gradi con j_a=0 richiedono almeno due aggiunte ciascuno, perché r_a=4. Se ℓ=3, tutti e tre i semi taglia2 sono gli unici aggiuntivi al grado0, quindi è C49. Se ℓ=2, rimane costo 1 (un solo fisso) ma almeno un grado senza taglia2. Se ℓ=1, già due gradi senza taglia2 richiedono almeno 4 aggiunte, costo 2 ne dà al più 3. Se ℓ=0, tre gradi richiedono almeno 6, costo 3 ne dà al più 4. Escluso.

## u=3

Allora L=6−ℓ. Per r_a≥5 usiamo il limite banale zero; per gli altri usiamo 6−r_a.
- ℓ=1: distribuzione (1,0,0) richiede 2+3+3=8 ma capacità7.
- ℓ=2: (1,1,0) richiede7 ma capacità6. (2,0,0) richiede **esattamente tre** aggiunte per ciascuno dei due gradi con r=3, quindi due bordi off-0 devono realizzare tutti e tre i loro responsivi. Ciascun grado mancante richiede almeno un h, e ogni bordo ne dà uno, quindi h=1 in entrambi. Ogni grado ha c=0 o2 per la regola a tre aggiunte; i due bordi danno c totale2, quindi entrambi devono dare il misto dello stesso grado. Ma un bordo dà h e c in gradi diversi, contraddizione per il bordo che dà h in tale grado.
- ℓ=3: a seconda della distribuzione (1,1,1),(2,1,0),(3,0,0) servono ≥6,5,6 contro capacità4.
- ℓ=4: soltanto la distribuzione (2,2,0) abbassa la domanda al livello della capacità3, ma dovrebbe allora attribuire **tutti e tre** i responsivi del bordo a un singolo grado, impossibile.
- ℓ=0: servono tre aggiunte in ognuno dei tre gradi, al massimo 9, cioè tre bordi off-0 tutti saturi. Come per ℓ=2 ciascun grado ha allora esattamente un h e dunque c=0 o 2. Ogni bordo dà un c, ma il totale 3 è dispari. Impossibile.

I conteggi sopra non dipendono da proprietà numeriche di Laderman; usano soltanto il modello di simmetria e rigidità/circuiti Strassen sui proiettati. Il controllo esatto dei coset è riprodotto da `fmm_v4_response_counts.py`.
