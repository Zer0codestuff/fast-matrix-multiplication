# Quattro scalature sono inevitabili per i 48 termini del 4×4 pubblico

**Ambito:** fissiamo le 48 direzioni tensoriali rank-one proiettive del circuito pubblico standard a 201 operazioni lineari, non la topologia dei circuiti che calcolano i fattori. Permettiamo qualsiasi gauge razionale nonzero, e qualunque circuito lineare razionale con add/sub, scalature e copie/segno gratuiti, nelle tre fasi di un algoritmo bilineare. Se un peso è trattato separatamente sul prodotto, costa una scalatura; se incorporato nella combinazione d'uscita fa parte della mappa lineare d'uscita. Nessun lower bound per tutte le decomposizioni rank-48 è implicito.

## Lemma del gruppo 2-primario

In un circuito lineare sugli input standard, consideriamo le classi dei vettori di coefficienti in Q^d/Z^d. Un'addizione non introduce un nuovo generatore di gruppo, mentre ciascuna scalatura ne introduce al massimo uno. L'insieme dei vettori è finito, e il sottogruppo che genera ha quindi una componente 2-primaria finita. Se sono state usate s scalature, la sua parte di ordine divisore di 2 è uno spazio F₂ di dimensione al massimo s. Questo vale per il circuito d'uscita dopo trasposizione: il principio di trasposizione conserva il numero di scalature.

Sia u una forma primitiva intera e γu la sua forma effettiva. Se v₂(γ)≤−a con a∈{1,2}, il gruppo contiene la classe u/2^a. Infatti si cancella il denominatore dispari con un multiplo intero, si inverte il numeratore dispari modulo la potenza di 2 e si riduce l'eventuale ordine maggiore a 2^a. Dunque la codifica 4u/2^a in (Z/4)^d dà il sottogruppo rappresentativo delle carenze 2-adiche richieste. Se il peso di un termine primitivo è 1/4, allora o il suo prodotto ha un peso nonunitario separato, oppure le carenze delle tre fasi, troncate a 2 ciascuna, sommano almeno 2.

## Certificato compatto: quattro termini, due coppie

Negli indici base zero dei file PLinOpt, si prendano le coppie `I=(3,16)` e `J=(8,27)`. Tutti e quattro i pesi primitivi sono 1/4. Per ciascuna delle tre fasi t, si considerino i sottogruppi M(t,I), M(t,J) di (Z/4)^16 generati dalle due forme primitive della coppia, ridotte modulo 4. Dal semplice replay dei coefficienti segue:

1. Ognuno di questi sei gruppi ha **4 elementi di ordine divisore di 2**. In particolare non è ciclico.
2. In ogni fase, le parti di ordine divisore di 2 dei due gruppi si incontrano **soltanto in zero**.

`python3 -B audit_tensor_scale_pairs.py` rilegge i file SLP, prova il tensore, ricalcola i pesi e verifica queste due condizioni enumerando soltanto i 16 combinatori di ciascun paio di vettori mod 4. File dati `TENSOR-SCALE-FOUR-TERM-CERTIFICATE.json`.

Una coppia non può essere coperta con budget totale 1. Se usa una scalatura separata su un solo prodotto, l'altro termine richiede ancora almeno una scalatura. Altrimenti una sola unità di budget può trovarsi in una sola fase e il gruppo delle carenze in quella fase sarebbe ciclico. Per raggiungere carenza 2 entrambi i termini dovrebbero mettere entrambe le unità in quella stessa fase; questo richiede contenere M(t,coppia), che non è ciclico. Per ogni fase, le parti di ordine divisore di 2 dei sottogruppi effettivamente richiesti dalle due coppie sono disgiunte per il punto 2; le loro dimensioni si sommano dentro la capacità totale della fase. Anche i pesi di prodotto delle due coppie si pagano separatamente. Quindi **2+2≤numero totale di scalature**.

Il circuit pubblico noto raggiunge 4 con 53+55+89=197 add/sub. Per battere 201 mantenendo le stesse direzioni tensoriali, servono dunque almeno 4 scale e **non più di 196 add/sub** per arrivare a 200. Cambiare soltanto gauge, anche ricostruendo tutt'e tre le topologie, non può ottenere un guadagno *di scalature*.

Per ulteriore riproduzione, `tensor_scale_lower.py` verifica indipendentemente tutti i 16 pesi 1/4 con una ricerca esaustiva delle carenze: 114 stati al budget 3, insoddisfacibile. La dimostrazione a quattro termini non dipende da quella ricerca né dal precedente certificato di quattro cicli validi per la sola topologia Sidebottom.
