# FMM-F47. Esclusione dei candidati interi a 48 che condividono almeno 42 addendi binari coi rank47 noti

**Risultato:** nessun algoritmo a 48 prodotti su Z o su Z₍₂₎ può ridurre a uno schema che conserva almeno **42** prodotti di AT47, KM47, C3, C4 o C5. Più in generale, si esclude la sostituzione con un solo prodotto extra di qualunque sottoinsieme dei 47 prodotti nativi i cui fattori sono lineari indipendenti in ciascuno dei tre modi. Non si presume che questi seed esauriscano le classi binarie o che tutti gli schemi a 48 abbiano una tale intersezione.

## Lemma diagonale binario

Sia Δₙ = Σᵢ eᵢ ⊗ eᵢ ⊗ eᵢ, anche immerso in spazi più grandi. Una sua decomposizione in n+1 addendi nonzero, a meno di flip, è una scissione di un addendo diagonale. Se in un modo i n+1 fattori sono indipendenti, ogni dyad nei due altri modi è singolarmente nello spazio delle fette, cioè lo spazio delle matrici diagonali. Ciascuno è rank-one, quindi è uno degli n elementi diagonali standard: due devono coincidere e si fondono.

In assenza di una coppia fondibile, tutte le marginali hanno dunque dimensione n e sono esattamente quelle native. Lo span delle righe della matrice dei fattori A è l'iperpiano ortogonale all'unica relazione u. Sia Dᵢ = bᵢ ⊗ cᵢ. La proiezione fuori diagonale di Dᵢ è uᵢ E per un'unica matrice E. E non è zero (altrimenti due Dᵢ coincidono). Gli Dᵢ con uᵢ=0 sono dyad diagonali standard distinti; ogni differenza di due Dᵢ con uᵢ=1 è diagonale di rango ≤2. Le differenze rispetto a un indice attivo fissato sono linearmente indipendenti, perché sono parte della base delle fette indotta dall'iperpiano u⊥.

Se ci sono almeno tre Dᵢ attivi, una differenza ha due coordinate diagonali nonzero (tre vettori binari distinti non possono essere a distanza di Hamming uno tutti tra loro). I due dyad corrispondenti sono confinati al blocco su quei due indici. E nonzero forza anche ogni altro dyad attivo nello stesso blocco: conoscere una voce fuori diagonale nonzero in quel blocco esclude qualsiasi coordinata dei fattori del dyad al di fuori dei suoi indici. Le differenze indipendenti in diagonale hanno dunque dimensione al più 2: vi sono esattamente tre attivi, e i n−2 inattivi sono i diagonali fuori blocco. I tre dyad del blocco sono indipendenti (una relazione proiettata fuori diagonale avrebbe somma dei coefficienti zero, poi contraddirebbe l'indipendenza delle differenze). Confrontando i coefficienti, anche i loro fattori A sono confinati agli stessi due indici. Se invece vi sono due soli attivi, l'unica relazione di A li rende uguali nel modo A. La loro differenza diagonale di rango uno dà una coppia fondibile; se di rango due, il blocco confinato contiene i due attivi e il terzo addendo inattivo sull'unico indice di blocco già coperto, con tutti gli altri invariati. In entrambi i casi non fondibili si riduce così alla decomposizione a tre di Δ₂. Delle 12 decomposizioni binarie di Δ₂ a tre addendi, sei sono scissioni e le altre sei si collegano con un flip. Se invece si fondono direttamente due addendi, rimane una decomposizione minima di Δₙ; per la stessa argomentazione sulle fette è esattamente quella diagonale, a riordino vicino.

## Le eccezioni fino a quattro addendi rimossi

Ogni seed ha fattori a due a due distinti in ciascun modo. Una tripla o è indipendente in ogni modo, o è dipendente in esattamente uno (49–55 triple eccezionali per seed). In quest'ultimo caso il tensore residuo è il gadget con fattori A = (1,2,3) e B=C=(1,2,4) in maschere binarie. Una decomposizione aggiuntiva che espande B o C a dimensione 4 induce dyad rank-one individualmente nelle fette, e le uniche direzioni rank-one sono i tre dyad originali: si fonde. Una marginale A di dimensione 4 è impossibile, poiché le sue fette sono matrici diagonali di parità pari e non contengono matrici rank-one. Restano quindi solo i gadget nel chart 3³, incluse eventuali nuove direzioni di A. Enumerazione esatta: 69 a quattro addendi, 27 split, 18 a distanza uno e 24 a distanza due.

Per quattro rimossi ogni marginale ha rango 3 o 4. In tutti e cinque i seed, oltre al caso indipendente, il censimento dà solo: un modo con circuito di taglia 3; un modo con circuito di taglia 4; due modi con circuiti di taglia 3 su triple diverse. Il modo terzo C può sempre essere preso pieno (dimensione originale 4). Una marginale candidata di dimensione 5 è indipendente e indurrebbe tutti i dyad opposti individualmente nello spazio delle fette. Se la marginale originale è piena, i soli rank-one del pencil sono i quattro vecchi dyad e si fonde: con un altro modo pieno, le colonne opposte distinte danno rango ≥2 a ogni somma di almeno due; se entrambi gli altri modi hanno circuito di taglia 3, Sylvester dà rango ≥2 su ogni supporto di 2, 3 o 4 (non sono dipendenti sulla stessa tripla). Se invece la marginale originale è deficiente, nello spazio delle fette bisogna rispettare la relazione di taglia ≥3; il modo C opposto è pieno e ogni somma di due o più resta di rango ≥2. Non esistono allora abbastanza dyad direttamente nello spazio delle fette per generarlo. Quindi ogni candidato non fondibile si immerge in 4³, fissando i vettori vecchi del residuo e includendo tutte le possibili direzioni aggiuntive.

Per enumerare il chart 4³ si scelgono le cinque etichette C come multiset dei 15 fattori nonzero con rango 4 (6.048 multisets). Risolviamo linearmente le quattro equazioni di fette A×B: c'è una relazione unidimensionale in C e tutte le soluzioni hanno un'unica matrice libera lungo quella relazione. Si fissa un prodotto rank-one fra i 225 del chart 4×4 per determinarla, poi si controllano gli altri quattro. L'esito esatto:

| Circuiti delle marginali | Decomposizioni a cinque termini nel chart | Split diretti | Massima distanza allo split |
|---|---:|---:|---:|
| Un circuito di taglia 3 | 144 | 84 | 2 |
| Un circuito di taglia 4 | 120 | 84 | 1 |
| Due circuiti di taglia 3 distinti | 214 | 84 | 4 |

La corrispondenza tra decomp locali e ambientali si fa tramite iniezione dei chart che fissa i fattori vecchi del blocco: il resto dei termini rimane intatto. Quindi ognuna è raggiungibile da uno split del seed originale; F42 esclude ogni endpoint, non solo il rappresentante locale. Per almeno 43 fattori condivisi, non rimangono casi.

## Replay

    python3 -B class-seeds/arbitrary-single/diagonal_one_extra.py
    python3 -B class-seeds/arbitrary-single/dependent_triple_extra.py
    python3 -B class-seeds/arbitrary-single/dependent_quad_extra.py

Per il censimento dei tipi di rimozioni usare anche il file relativo della stessa cartella.

## Estensione: almeno 42 prodotti conservati (fino a cinque rimozioni)

Il censimento dei cinque seed dà dieci tipi simultanei non diagonali per 5 rimozioni. Le relazioni in ciascun modo si registrano nel sottospazio binario delle dipendenze tra i cinque indici; ombreggiamo solo per permutazione simultanea degli indici e permutazione dei modi. Per ogni tipo e ogni modo si verificano direttamente le 31 somme dei cinque dyad trasversali vecchi: sono tutte nonzero, e le uniche rank-one sono i cinque dyad singoli. Se una marginale candidata fosse di rango 6, i singoli dyad lungo tale marginale apparterrebbero allo spazio delle fette. Se la marginale vecchia era piena, ciò dà una coppia fondibile e una scissione; se era deficiente con una relazione di peso almeno 3, i singoli dyad ammessi non generano lo spazio delle fette, dunque è impossibile. Restano chart 5³; eventuali direzioni fuori dallo spazio nativo precedente sono catturate estendendo una base che fissa i fattori vecchi.

L'enumeratore C++ percorre le liste di sei fattori C nonnulli con ripetizione, verifica che contengano il marginale C vecchio e risolve le equazioni delle fette. Nei tipi con C vecchio pieno sono 999.936 liste di rango 5. Nei due tipi 4³ la stessa enumerazione include altre 26.740 liste di rango 4 con il marginale C richiesto. Il kernel della matrice C è allora di dimensione uno o due. Gli addendi con la stessa etichetta di kernel condividono la stessa correzione di matrice; la tabella completa dei 961 dyad rank-one in 5×5 enumera tali possibilità senza campionamento. Quando ci sono tre etichette nonzero (dimensione del kernel due), la terza correzione è la somma delle prime due. Ogni soluzione è verificata anche esplicitamente sul tensore 5³. Risultato: le decomposizioni nei dieci tipi sono 309, 333, 285, 285, 379, 522, 333, 309, 555 e 513; ciascuna è raggiungibile da uno split in al più cinque flip binari. Quindi **nessun candidato intero rank48 può avere almeno 42 prodotti binari in comune** con uno dei cinque rank47 noti.

Replay:
    python3 -B class-seeds/arbitrary-single/seed_removal_types.py 4
    python3 -B class-seeds/arbitrary-single/seed_removal_types.py 5
    clang++ -O3 -std=c++20 class-seeds/arbitrary-single/dependent_quint_extra.cpp -o class-seeds/arbitrary-single/dependent_quint_extra.run
    python3 -B class-seeds/arbitrary-single/dependent_quint_extra.py

Controllo indipendente per gli otto tipi che hanno un modo pieno: python3 -B class-seeds/arbitrary-single/dependent_full_axis_bucket.py 5 . In questo controllo non si enumerano le liste C. Lo span W dei dyad A⊗B vecchi ha dimensione n; in una decomposizione non già scissa i n+1 dyad sono indipendenti e appartengono a W più un solo coset nonzero. Nel coset almeno due devono essere presenti, e la loro differenza in W ha rango uno o due. Enumerando ogni tale differenza e le sue separazioni in due dyad si ricostruiscono tutti i bucket possibili. Si scelgono poi n+1 dyad indipendenti dagli originali e da un bucket, con span che contiene W; i fattori C sono le coordinate uniche del target in tale span. I conteggi per gli otto tipi concordano esattamente.
