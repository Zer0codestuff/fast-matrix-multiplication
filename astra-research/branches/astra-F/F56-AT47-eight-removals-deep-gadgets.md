# FMM-F56. Ultimi dieci tipi sotto otto rimozioni in AT47

Questo checkpoint considera **solo** il seed binario AT47 e schemi che ne mantengono almeno 39 prodotti letterali. F47–F52 trattano sette modifiche e tutti i casi con marginale piena. F54 e F55 trattano il corango uno nel modo speciale o in un modo non speciale. Restano 132 scelte di rango (6,6,6) e sei di rango (5,6,6), dieci tipi a meno di permutazione dei prodotti, dei modi e cambi di base indipendenti (lista in deep_n8_minimal.json).

## Rango 8 e unica decomposizione minima

Per ogni tipo, fissiamo un modo di rango locale sei. Nel supporto conciso, la lista di dyad rank1 ha al più 3969 elementi. Lo spazio \(W_0\) delle fette ha dimensione sei. Un algoritmo minimale di al più 8 addendi ha dyad indipendenti nel modo fissato: altrimenti si sceglierebbe una base del loro span e si ottiene un algoritmo più corto, assorbendo le combinazioni nei coefficienti del terzo modo. Il quoziente del pairspan modulo \(W_0\) ha quindi dimensione al più 2.

La lista esatta contiene il bucket zero, tutti i bucket di quota uno e tutti i piani da due generatori \(q,t\), le cui classi attive sono tra \(q,t,q+t\). Se i tre bucket sono singleton, la loro capacità è \(\le |G_0|+3\) e può essere tagliata solo se non basta. Si sceglie ogni insieme indipendente di dyad con la cardinalità richiesta e si risolvono le sei coordinate; ogni ricostruzione è verificata come tensore binario. Per tutti dieci i tipi c'è **una sola** decomposizione di al più otto prodotti: quella nativa di otto. Gli spazi dei dyad nativi contengono solo gli otto dyad rank1 del tipo, poiché sono sottospazi di un pairspan ambientale AT47 non speciale o di quello speciale la cui unica rank1 aggiuntiva richiede la somma di tutti i 47.

Un candidato a nove prodotti non conciso è necessariamente uno split di uno degli otto prodotti. Infatti si può proiettare un fattore esterno a zero preservando lo spazio marginale nativo: gli otto prodotti rimasti, dopo la proiezione, sono necessariamente i nativi per unicità. Gli altri due fattori di ciascuno degli otto sono quindi nativi. Nel modo esterno, una coordinata lineare nulla sul supporto nativo impone che il dyad opposto dell'addendo eliminato sia nello span dei dyad nativi; può solo coincidere con uno di essi. Sottraendo i contributi nei dyad indipendenti si conclude che precisamente un termine è stato diviso nello stesso modo. La prova non assume che lo spazio del candidato di partenza sia conciso o che l'estensione abbia dimensione uno.

Una decomposizione di nove con dyad dipendenti in qualche modo ha pairspan di dimensione al più 8, e di dimensione non minore di 8 per il rango appena provato. Scegliendo una base di otto dyad si ricostruisce la decomposizione nativa, così il pairspan coincide con quello nativo e contiene solo otto dyad rank1: si ripete esattamente un dyad e perciò si tratta ancora di uno split. Resta dunque solo il caso conciso con nove dyad indipendenti.

## Quota 3, enumerazione nella geometria di Fano

Si fissa un modo di rango sei; il pairspan di un candidato ha dimensione nove, quindi modulo \(W_0\) si ha un sottospazio di dimensione tre con sette classi nonzero, i punti di un piano di Fano. Il bucket zero e le sette classi devono contenere in totale almeno nove dyad. Il C++ enumera ogni piano di capacità sufficiente:

1. Con almeno cinque classi nonzero attive c'è una linea interamente attiva, perché in \(\mathbb F_2^3\) un insieme privo di triple \(a,b,a+b\) ha al più quattro elementi (le traslate per un punto del cap sono disgiunte dal cap). Appoggiare due generatori sulla linea e un terzo su una classe attiva esterna alla linea ricostruisce tutto il piano.
2. Con al più quattro classi attive, almeno una è pesante, poiché \(|G_0|\le3\). Due classi pesanti distinte possono fungere da primi due generatori e una classe attiva esterna da terzo. Se una sola classe è pesante, la sua capacità più \(|G_0|+3\) deve raggiungere nove, e si provano tutte le coppie di singleton compatibili.

Ogni insieme indipendente di nove dyad nel piano si controlla sulle sei fette con eliminazione binaria esatta. Conserviamo unicamente i candidati che perdono tutti e otto i prodotti locali nativi, dato che altrimenti almeno 40 prodotti del seed ambientale restano letteralmente presenti e si applica F51. Qualsiasi soluzione trovata viene ricontrollata anche in Python su tutte le coordinate; nessun esito del codice è una stima probabilistica.

Replay:

    cd class-seeds/arbitrary-single
    python3 -B deep_n8_minimal.py
    clang++ -O3 -std=c++17 deep_n8_exact.cpp -o deep_n8_exact.run
    python3 -B deep_n8_exact.py

Per la complessità i risultati separano i piani di capacità sufficiente, le basi di nove dyad e le decomposizioni. I dieci tipi sono quelli marcati con marginale massima ≤6 in seed_removed_8_types_no_full.json, il cui censimento è indipendente dai due verificatori locali.

## Esito riprodotto

I dieci tipi contano 18.679.795 piani locali di capacità sufficiente, 48.547 basi dyadiche indipendenti di taglia nove e 10.953 decomposizioni esatte di nove termini. **Nessuna** sostituisce tutti gli otto prodotti nativi. Con F47–F55, ne segue che **un rango48 intero non può ridursi a uno schema che conserva almeno 39 prodotti letterali di AT47**: sono coperte tutte le 314.457.495 scelte a otto rimozioni. È un limite di vicinato di un seed binario, non una conclusione sul rango intero globale o sugli algoritmi razionali.

### Estensione KM47 verificata

Il censimento indipendente di KM47 lascia 108 scelte profonde, classificate in dieci tipi. Due sono isomorfi a tipi AT47 già certificati tramite i codici esatti delle relazioni e otto sono nuovi. Tutti gli otto nuovi passano entrambi i verificatori (rango locale esattamente 8, unico schema minimo; zero rank9 senza alcun prodotto nativo). Poiché i due modi non speciali di KM47 sono chiusi da F55 e quello speciale da F54, **anche KM47 esclude un rango48 intero che mantenga almeno 39 prodotti binari letterali**. Replay: class-seeds/arbitrary-single/deep_n8_other_types.py KM47.

### Estensione C3 verificata

C3 lascia esattamente 138 maschere profonde, in tredici tipi. Tre si trasferiscono da AT47 per equivalenza esatta dei tre codici di relazione; tutte le altre passano i replay del rango minimo. Nove tipi nuovi non hanno sostituzione rank9 che tocchi tutti e otto. Il tipo 0 ne ha invece **36** localmente in binario: occorre controllare davvero il lift, non assumere un'identità dei componenti. Nelle sue due posizioni C3 (maschere 11269994254392 e 9350412307488), tutti i **72** schemi ambienti sono verificati nelle 4096 coordinate binarie ma falliscono il Jacobiano modulo4 completo. L'esclusione C3 è quindi integrale, non una rigidità binaria assoluta. Con F54 e F55 (verifica non speciale diretta nel modo 0, e isotopia certificata verso il modo 2) anche **C3 esclude un rango48 intero che mantenga almeno 39 prodotti binari letterali**. Transcript indipendente class-seeds/arbitrary-single/deep_n8_other_types_ambient_mod4.json.

### Estensione C4 verificata

C4 lascia 108 maschere profonde, in sette tipi: due trasferiti da AT47, uno già verificato per C3 e quattro nuovi. Gli ultimi quattro hanno rango locale esattamente otto e unica decomposizione minima, e nessuno dei loro rank9 locali sostituisce tutti e otto. Con F54 e F55 (verifica non speciale diretta modo 0, e isotopia certificata modo 2), **C4 esclude un rango48 intero che mantenga almeno 39 prodotti binari letterali**. Per C5 i due soli tipi profondi (108 maschere) coincidono esattamente con due già chiusi per AT47; rimane da riportare il replay del caso codim1 non speciale nel file F55.

Il replay C5 si è concluso anche nel caso codim1 non speciale (F55), quindi **C5 esclude allo stesso modo un rango48 intero che mantenga almeno 39 prodotti binari letterali**. Insieme, F47–F56 danno la soglia uniforme per tutti e cinque i seed AT47, KM47, C3, C4, C5: 1.572.287.475 scelte (contando separatamente i cinque seed, non pretendendo che le scelte siano algoritmi distinti), e nessun candidato integrale nel relativo vicinato di raggio otto. Rimangono aperti schemi binari più lontani da tutte e cinque le famiglie/isotopie e la domanda di rango 48 su Z in generale.
