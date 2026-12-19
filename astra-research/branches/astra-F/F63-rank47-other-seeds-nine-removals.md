# F63 — Raggio nove: C3, C4, C5, KM47

Obiettivo: se esiste un algoritmo intero a non più di 48 prodotti che
mantenga almeno 38 prodotti letterali modulo 2 di un seed binario a
47, escluderlo senza usare l'equivalenza di flip come se fosse
un'equivalenza aritmetica. Non si presume che un algoritmo razionale
con denominatore pari definisca la stessa riduzione. F55/F56 già
chiudono il raggio otto per tutti e cinque i seed; F57 è il caso AT47
a raggio nove.

## Censimento e unicità locale

In ciascun seed il DFS con potatura monotonica delle tre marginali
conta tutte le 1.362.649.145 scelte di nove prodotti. F54–F55 coprono
le marginali di rango otto o nove. Restano le seguenti scelte profonde,
di rango al massimo sette in tutte le marginali:

| Seed | Scelte profonde | Tipi locali |
|:--|--:|--:|
| C3 | 6.955 | 372 |
| C4 | 7.725 | 268 |
| C5 | 4.602 | 29 |
| KM47 | 5.173 | 343 |

**Tutti** questi tipi locali hanno rango binario esattamente nove e
una sola decomposizione minima, quella nativa: (1) una corrispondenza
esatta dei tre codici di dipendenze riusa una prova AT47/F57; oppure
(2) un censimento indipendente di pairspan con quota 0–2 quando una
marginale ha rango 7, e anche quota 3 nei resti speciali di rango 6.
La contabilizzazione delle maschere per trasferimento / prova nuova
è C3 4.296 / 2.659, C4 4.509 / 3.216, C5 4.560 / 42, KM47 3.821 / 1.352.

Di conseguenza un'ipotetica nuova soluzione a 48 che condivida esattamente
38 prodotti ha dieci prodotti residui nonzero, senza parti non-concise
o dipendenze pair-dyadiche: il meccanismo di proiezione/split F56–F57
altrimenti riporterebbe ai casi di raggio già chiuso. L'unico prodotto
invisibile con nove prodotti minimi vecchi resta il caso precedente F41.

## Trasferimento orbitale del controllo mod4

Le preesistenti mappe tra i frame estesi dei cinque seed mappano i
centri di switch, non sono tutte simmetrie dei rispettivi seed. Per
C3 non si possono riusare i frame di AT47 come gruppo. Si è quindi
calcolato il frame esteso di ciascun seed verso *sé stesso* nei due
orientamenti, mantenendo soltanto le mappe che fissano il 48esimo
indice, il cui terzo fattore è zero. La traslazione affine dei
coefficienti è allora zero. Ogni mappa rimasta è un'isotopia GL4³,
eventualmente composta con trasposizione che inverte due modi.
La moltiplicazione matriciale binaria verifica ogni fattore nelle
tre coordinate e la chiusura del gruppo di permutazioni.
Si ottengono rispettivamente 4, 12, 12, 2 permutazioni per C3, C4,
C5, KM47, e 12 per AT47. Ogni tale mappa si solleva a un'isotopia
modulo 4 perché le matrici 4×4 invertibili modulo 2 hanno determinante
dispari e dunque sono invertibili modulo 4. Questo giustifica il
trasferimento dei filtri F57, non quello per flip generici.

Sull'asse C3 le 6.955 maschere formano 1.799 orbite; il primo taglio
doppio annulla **5.526**, con 1.429 superstiti. Il campione diretto
iniziale da 3.300 maschere ha poi verificato lo stesso risultato a
ogni collisione di orbita, senza disaccordi. Su C4, 691 orbite,
**5.022** bloccate e 2.703 superstiti. Su C5, 410 orbite,
**4.482** bloccate e 120 superstiti. Il replay su KM47 segue la stessa
procedura. Queste sono impossibilità effettive modulo 4 grazie
all'unicità minima già certificata; la sopravvivenza al controllo
non costituisce evidenza di un lift.

Il filtro simultaneo a un esterno e le ricerche Fano disgiunte a dieci
prodotti sono conservati nei loro journal. Una ricerca Fano negativa
a margine 7 si trasferisce per identità di tipo, ma una ricerca quota 3
sul tipo 6×6×6 testa solo la lunghezza nove e **non** è un certificato
contro la lunghezza dieci. I candidati a dieci vanno ricostruiti, verificati
in ambiente e provati singolarmente modulo4. Nessun candidato positivo
va promosso a intero in assenza della verifica intera esatta.

## Replay

Da class-seeds/arbitrary-single; sostituire NAME col seed. Il primo
loop produce sia il log sia tutte le maschere profonde:

    ./deep_removals_census.run 9 7 yes <seed_removal_ranks_NAME.in \
      >deep_removals_NAME_n9_postcodim1_masks.txt \
      2>deep_removals_NAME_n9_postcodim1.log
    python3 -B deep_removals_types.py 9 NAME
    python3 -B deep_n9_cross_seed_min.py C3 C4 C5 KM47
    python3 -B n9_seed_stabilizers.py
    python3 -B deep_n9_seed_outer_orbits.py C3 C4 C5 KM47
    python3 -B deep_n9_seed_joint_orbits.py C3 C4 C5 KM47
    python3 -B deep_n9_cross_seed_fano.py C3 C4 C5 KM47

Dati aggiornabili: deep_removals_NAME_n9_postcodim1_masks_local_outer_mod4_0_201_verified_orbits.json,
il suo corrispettivo joint80000, deep_n9_cross_seed_fano.jsonl,
deep_n9_cross_seed_fano_C5.jsonl, e l'audit dei candidati
deep_n9_cross_seed_ambient*.jsonl. Non sommare due volte i tagli sullo
stesso sottoinsieme; non contare come negativi i timeout.

## C5 chiuso

I 120 superstiti del taglio doppio sono di otto tipi, tutti con
marginale massima sette. Il replay disgiunto a dieci prodotti (con
trasferimenti di identità locale e nuovi censimenti Fano) dà zero
candidati in tutti gli otto. Non serve un ulteriore taglio modulo4.
Con F54/F55 nei resti corango ≤1 e F56 per i raggi inferiori, questo
dimostra che **nessun algoritmo intero a ≤48 conserva almeno 38
prodotti letterali modulo 2 del seed binario C5**. Non afferma
l'impossibilità di una riduzione binaria a 48 con tale overlap: il
taglio doppio è aritmetico. Non afferma risultati analoghi per C3,
C4, KM47, AT47, dove a raggio nove rimangono maschere aperte.

Replay conclusivo mirato:

    python3 -B deep_n9_cross_seed_fano.py C5 --force-at --seconds 360 \
      --journal-tag _C5

La riga finale certificata è tally C5 29 {fano:120, double_outer:4482}.

KM47: il primo taglio doppio, completato su 2.591 orbite,
blocca 4.646 delle 5.173 maschere e ne lascia 527. I candidati residui
vengono verificati col replay Fano mirato (journal _KM47), senza
contare due volte i risultati già trasferiti. C5, raggio 10 (nuovo e
non chiuso): il censimento di 741 shard ha già contato tutte le
5.178.066.751 scelte e individuato 136.206 maschere profonde.

### Filtraggio simultaneo nei tre modi

I controlli precedenti del kernel simultaneo fissano una sola correzione
per tutte le righe *entro* un modo, ma possono scegliere correzioni
diverse nei tre modi. Un filtro più forte impone **un'unica** correzione
affine dei prodotti fissi che faccia scendere contemporaneamente i
ranghi dei tre fasci, in ciascun modo ≤10−r_m. Si fattorizzano le tre
matrici residue come X_m Y_m con esattamente quella dimensione interna,
dopo proiezione delle fette native e cambio di base iniettivo nello
spazio delle righe, e si impongono insieme tutte le equazioni di parità
con le stesse coordinate libere della correzione. La differenza fra
somma delle tre dimensioni affini individuali e dimensione condivisa
misura la parte accoppiata; se è zero, i tre test sono equivalenti
alla versione separata.

Campione C3: 40 orbite già superstiti del kernel separato. UNA orbita di
quattro maschere (rappresentante 571504395266, accoppiamento di rango 2)
è ora impossibile; 38 orbite ammettono una correzione sui fasci, non un
lift tensoriale, e una è disaccoppiata. L'impossibilità è verificata con
XOR-SAT e una codifica CNF separata, certificato DRAT verificato
(5.686 variabili, 18.960 clausole; 1.386 clausole e 1.542 lemmi nel nucleo).
Quest'orbita era già esclusa dal replay binario Fano: non incrementare i
conteggi di copertura, ma dimostra che la disuguaglianza nei potenziali
mod4 è realmente più stringente dei tre controlli separati.

Riproduzione in class-seeds/arbitrary-single:

    python3 -B local_outer_joint_three_sat.py \
      deep_removals_C3_n9_postcodim1_masks_local_outer_mod4_0_201_verified_orbits_joint80000.json \
      --name C3 --isotopes --sample 40 --seconds 12
    python3 -B local_outer_joint_three_proof.py --name C3 --mask 571504395266
    ../../rank48-public/proofs/drat-trim.run \
      joint_three_C3_10_571504395266_cadical.cnf \
      joint_three_C3_10_571504395266_cadical.drat -w

Applicando il test accoppiato alla frontiera C3 non già esclusa dai
pairspan, sono emerse altre **due** orbite, otto maschere effettivamente
nuove. Rappresentanti 567238206721 e 568446682368, accoppiamento di
rango 2 e 3. I due certificati CNF indipendenti sono entrambi
VERIFIED da drat-trim. Nessuno dei due era già chiuso dai journal Fano
al checkpoint; nella contabilizzazione successiva usare l'unione
delle maschere in caso di sovrapposizioni.

## C3 chiuso (05:16 CET)

L'unione senza doppioni, verificata da deep_n9_cross_checkpoint.py,
delle 6.955 maschere C3 dà **5.526** doppio-esterno, **838** kernel
aggiuntivo entro ciascun modo, **8** singola correzione congiunta
nei tre modi e **583** assenza di gadget binario disgiunto a dieci:
zero residui. Insieme a F54–F56, questo dimostra per C3 la stessa
chiusura intera a raggio nove ottenuta prima per C5, senza affermare
un'impossibilità binaria generale a tale overlap.

L'ultimo replay Fano usa il nuovo filtro di novità: se Z è lo span
dei dyad di rango uno nel coset zero, una classe attiva q ha
dimensione nuova d_q data dalle differenze interne modulo Z.
Un piano con p classi attive offre rango dyadico al più
dim(Z)+p+somma_q d_q. Le differenze di rango uno sono già in Z.
Si escludono quindi piani senza capacità oppure si ancorano quelli
a bassa occupazione soltanto a bucket produttivi. Tutti i tipi
che erano in timeout sono rigiocati esattamente; ad esempio C3 48 e
49, e KM47 83. Il nuovo enumeratore ha recuperato regressioni
positive piantate e ogni candidato emesso è verificato in ambiente.

    python3 -B deep_n9_novel_replay.py 48 49 61 197 211 212 272 --name C3
    python3 -B deep_n9_cross_checkpoint.py

Il SAT ambiente modulo4 completo del rappresentante C3
551131614496 ha risposto UNKNOWN nel run limitato: **non** è
contato fra le esclusioni; il caso viene escluso invece dal replay
binario disgiunto. Il controllo positivo recupera e verifica
esattamente modulo4 una pianta nested-Strassen intera a 49.

## KM47 chiuso (05:18 CET)

Checkpoint verificato, 5.173 = 4.646 doppio-esterno + 218 kernel
simultaneo entro modo + 309 assenza binaria di sostituzione disgiunta.
Restano zero maschere. Anche per KM47 nessun algoritmo **intero** a ≤48
conserva almeno 38 prodotti del seed nella sua riduzione binaria.
Il replay conclusivo usa il journal diretto e il nuovo filtro di novità:

    python3 -B deep_n9_novel_replay.py 83 9 43 62 170 274 276 295 \
      307 316 324 335 --name KM47
    python3 -B deep_n9_cross_checkpoint.py

C4 e AT47 non sono ancora interamente chiusi al raggio nove.

## C5 raggio dieci (frontiera, non chiuso)

Il censimento dei 741 shard classifica 136.206 maschere profonde
(su tutte le 5.178.066.751) in 1.068 tipi. Tutti i tipi hanno
rango locale binario esattamente dieci e minima unica: 1.066 via
censimento di quote 0–2 nel modo con margine 8 (usando solo direzioni
che passano i quozienti di Koszul), i due tipi con massimo 7 sono
verificati anche in quota 3. Pertanto i 73.422 tagli doppio-esterno
sono effettive esclusioni modulo4, conseguenza di F57, non un
conteggio condizionale su minime ancora ignote. Restano 62.784 maschere
prima dei replay Fano; la coda 

deep_n10_C5_fano_queue.py ha già escluso i tipi più pesanti, con
10.512 e 5.256 maschere dei due primi tipi senza alcuna sostituzione
binaria disgiunta a undici. Verifiche e candidati eventuali
sono nei journal, senza doppio conteggio.

## C4 chiuso (05:24 CET)

Il censimento di 7.725 maschere profonde a raggio nove è chiuso:
**5.022** doppio-esterno, **1.932** kernel, **771** assenza esatta
del gadget disgiunto a dieci. I tre insiemi sono contati in
ordine e senza sovrapposizioni. Quindi C3, C4, C5 e KM47 hanno la
stessa conclusione intera: nessun ≤48 integrale mantiene 38 o più
dei vecchi 47 prodotti in riduzione binaria. Nessun bound globale,
e non va reinterpretato come esclusione binaria a tutti gli overlap.

Il filtro di novità rank-one si applica al quoziente locale: con Z
span dei dyad nel coset zero, la capacità di un piano con p bucket
attivi è al più dim(Z)+p+somma d_q, dove d_q è la dimensione delle
differenze interne del bucket modulo Z. Si verifica inoltre che
un eventuale coloop tra tutti i dyad disponibili abbia un
coefficiente necessariamente fisso in ogni base (dal quoziente
per gli altri dyad). Un coloop nativo costretto a conservare
il suo vecchio coefficiente esclude qualunque base disgiunta.
I replay a disgiunzione piena usano questi controlli esatti prima
dell'enumerazione; le regressioni positive recuperano gli schemi
piantati quando la disgiunzione non è imposta.

    python3 -B deep_n9_novel_replay.py 67 68 87 99 140 143 152 209 212 \
      219 223 224 225 227 228 235 250 253 254 --name C4
    python3 -B deep_n9_cross_checkpoint.py

I trasferimenti verso AT47 si fanno soltanto per identità verificata
dei codici di relazioni del gadget e preservano disgiunzione rispetto
alla sua decomposizione minima nativa. Sono conteggiati separatamente
da deep_n9_checkpoint.py quando non c'è già un certificato locale AT47.

## AT47 e conclusione sui cinque seed (05:31 CET)

Il censimento AT47 al raggio nove è chiuso con **0** maschere pendenti e
**0** candidati positivi pendenti. Le **9.045** maschere profonde sono
partizionate in 5.370 doppio-esterno, 591 esterno singolo e/o correzione
congiunta, 2.856 gadget binari esclusi direttamente, 228 gadget esclusi
per trasporto con codice esatto di relazioni. Le ultime tre code mirate
sono terminate senza eccezione e con replay negativo in ogni tipo.
I journal sono `deep_n9_cross_seed_fano_novel_AT47_last{1,2,3}.jsonl`;
`deep_n9_checkpoint.py` riconta l'unione senza doppio conteggio.

L'enunciato comune è ora dimostrato per tutti i cinque seed a 47
**C3, C4, C5, KM47, AT47**: un algoritmo a non più di 48 prodotti
su **Z** non può, ridotto modulo 2, contenere 38 prodotti distinti
letteralmente uguali a quelli di uno di questi seed. Vale per i centri
equivalenti trasportati da isometrie binarie verificate quando si
applica il loro trasporto integrale/modulo 4 verificato; non implica
che gli algoritmi soltanto binari debbano differire in dieci posti.
Non si deduce un limite globale sul rango intero o razionale.

## C5 raggio dieci chiuso

Il checker deep_n10_C5_checkpoint.py ritorna ora **0** maschere
aperte su **136.206** profonde. In unione disgiunta: **73.422**
escluse al doppio-esterno modulo4, **62.784** per assenza del
gadget binario disgiunto di lunghezza undici. I tagli ulteriori
DRAT sono tutti sovrapposti, non si gonfia il totale.
Tutti i 1.068 tipi hanno minima locale unica di 10 prodotti.
Il teorema riguarda un lift **intero** a ≤48: la sua
riduzione modulo2 non può conservare 37 prodotti distinti
letteralmente uguali a quelli del centro C5. Occorrono
almeno undici cambi del centro. Nessuna impossibilità
globale su Z e nessun nuovo rank48 intero trovato.

Il motore signal con cache riproduce le stesse liste di
modelli piantati e gli stessi contatori del motore precedente.
Riusa l'eliminazione della retta e visita il coset esterno
una volta via marcatori sugli id, senza allocare ogni volta
una tabella hash. Nei campioni 689, 672, 637 il replay
sostituisce rispettivamente 4,04→2,06 s, 4,28→3,31 s,
2,17→1,16 s. Tutti gli esiti definitivi sono nel journal
deep_n10_C5_fano.jsonl e verificabili senza usare lo stato
del processo eliminato a favore del motore più veloce.

    python3 -B deep_n10_C5_checkpoint.py
