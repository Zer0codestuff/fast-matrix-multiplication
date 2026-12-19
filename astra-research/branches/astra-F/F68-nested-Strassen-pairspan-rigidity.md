# F68 — Rigidità dei dyad interni per tutte le foglie Strassen isotopate

**Risultato strutturale, in F2 e caratteristica zero.**
Qualunque composizione Strassen² con le sette foglie
Strassen ciascuna sottoposta a un'isotopia invertibile
indipendente ha, in ogni modo, un pairspan di dimensione
49 che contiene precisamente le 49 rette rank-one
natie. Una decomposizione del tensore 4×4 a non più di 48
prodotti non può quindi usare solo dyad di questo
pairspan. L'enunciato vale per tutta la famiglia infinita
delle perturbazioni intere ammissibili, non soltanto per
il campione di F60, e non vieta alcun algoritmo fuori dai
pairspan in questione.

## Locus elementare per Strassen 2×2

Per ciascuno dei tre modi, il pairspan elementare W0 è
di dimensione 7 e le sue rette nonzero di rango uno
sono esattamente i sette originali. Sopra F2 vengono
provate direttamente tutte le 225 coppie (x,y) nonzero
di dimensione quattro. Sopra la chiusura algebrica di Q
si usa la proiettivizzazione P3×P3, partizionata nei
16 chart disgiunti del primo indice nonzero in ciascun
fattore. Si rende quell'indice uno, i precedenti zero.
Le nove equazioni sono l'annullatore lineare di W0
applicato a x⊗y. Le basi di Gröbner sono (1) nei dieci
chart vuoti; negli altri cinque chart non doppi
determinano tutte le coordinate mediante equazioni
lineari. Nel chart doppio (0,0), le coordinate restanti
sono lineari in b3 e l'equazione finale è b3²−b3=0.
Le sette rette restano con sette fattori sinistri e
sette destri proiettivamente distinti. Le basi, identiche
nelle tre orientazioni adottate, vengono ricostruite
esattamente dal piccolo F0 e interamente salvate.

## Passaggio a Strassen²: argomento senza campionamento

Scriviamo i due spazi dei fattori nel modo scelto come
Aout⊗Ain e Bout⊗Bin. Siano D1,...,D7 i dyad esterni
indipendenti, e Wi i pairspan delle sette foglie interne
dopo le rispettive isotopie. A riordino delle coordinate,
il nuovo pairspan è la somma diretta
W = somma_i (D_i ⊗ W_i), di dimensione 7·7.

Sia a⊗b un dyad nonzero contenuto in W, senza assumere
che a o b siano separabili tra livello esterno e interno.
Contraendo indipendentemente contro due funzionali sulle
coordinate interne si ottiene un dyad esterno
a(u)⊗b(v) in W0. Se, per esempio, le contrazioni di a
avessero immagine di dimensione almeno due, fissare una
contrazione nonzero di b produrrebbe due rette
rank-one distinte di W0 con lo stesso fattore destro.
Il locus elementare lo vieta. Scambiando a e b, entrambi
i fattori devono quindi separarsi nei due livelli.
Il dyad esterno appartiene a una delle sette rette; per
l'indipendenza dei D_i, il suo dyad interno appartiene
precisamente a W_i. L'isotopia di foglia preserva il
locus rank-one, riducendolo alle sue sette rette natie.
Queste sono esattamente le 49 rette dichiarate. Nella
base dei 49 dyad il tensore 4×4 ha 49 coefficienti
residui nonzero: ometterne anche uno non può esprimerlo.

Si dimostra una rigidità della quota zero, non una
rigidità di quota uno o due per tutta la famiglia.
Quelle quote erano state chiuse separatamente solo
nel seed Strassen² standard (F60).

## Costruzioni distinte verificate

Un controllo ulteriore su tutti i 265 schemi interi
prodotti in F60 ricalcola tutte le 4.096 coordinate
sopra Z. Il multinsieme dei profili di tracce dirette
a due prodotti distingue **almeno 236 orbite binarie**
di questo campione sotto isotopia GL4(F2)^3 e le
permutazioni standard dei modi, tutte fuori
dall'orbita DPS201. In ciascun profilo si usano i
ranghi dei fattori e le tracce tr(A_i B_j C_k)
con soltanto due indici di prodotto distinti.
Un'isotopia li conserva per cancellazione dei cambi
di base ciclici; la permutazione dei prodotti permuta
i profili e una permutazione dei modi scambia i sei
pattern verificati. L'uguaglianza del fingerprint
non è prova d'equivalenza e non si fa una pretesa
di inequivalenza sotto isotopie razionali con poli al 2.

    cd class-seeds/arbitrary-single
    ../../../../../.local/env/bin/python -B strassen_nested_pairspace_symbolic.py
    python3 -B strassen_nested_49_pair_fingerprints.py

Nessun nuovo rango48 su Z o Q viene dichiarato.

## Rafforzamento: ogni campo, senza eccezioni di caratteristica

Il passo base Strassen 2×2 si può certificare già sopra Z,
non solo con Gröbner sopra Q più il controllo F2.
Il minore delle sette colonne 0,1,3,6,8,9,12
(indici 0-based nella matrice dei sette dyad) ha
determinante ±1 in ciascun modo. Le nove relazioni
dell'annullatore hanno coefficienti interi e restano
una base dell'annullatore in ogni caratteristica.
In tutti i 16 chart e tutti i tre modi, il replay
strassen_nested_pairspace_all_fields.py effettua
riduzioni e S-pair **solo in Z[x]**, con divisori
monici e normalizzazione esclusivamente di segno.
Verifica che ciascun polinomio della base triangolare
prima calcolata sopra Q sia conseguenza dei bilineari
iniziali già in Z[x]. Quindi nessuna prova dipende
da una divisione per un primo. L'unico polinomio quadratico resta
b3(b3−1)=0, con due soluzioni distinte in ogni campo.
I sette fattori proiettivi sono distinti nei due modi
anche in caratteristica due e per ogni altra
caratteristica (le coordinate sono 0, ±1, e le
separazioni di supporto o di segno restano, salvo
l'eventuale identificazione al 2 già verificata).

Di conseguenza l'argomento tensoriale di F68 si applica
**a ogni campo e alla sua chiusura algebrica**; il
pairspan di ogni composizione con foglie isotopate
indipendentemente non può essere ristretto a ≤48 dyad
interni per esprimere il tensore 4×4. Non è un lower
bound globale o per estensioni esterne al pairspan.

    ../../../../../.local/env/bin/python -B strassen_nested_pairspace_all_fields.py
