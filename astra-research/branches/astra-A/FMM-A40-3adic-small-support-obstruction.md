# A37–A40. Ostruzione di reticolo a supporto piccolo, certificato A33 (7×7×9, 313)

Fissare uno dei tre modi e lo spazio E generato dai 313 prodotti proiettati nei due modi restanti. Normalizzare ciascuno dei due fattori a vettore intero primitivo, trasferendo il coefficiente scalare nel modo omesso. Sia P_i la base dei prodotti primitivi risultanti e L₀=Σ Z₃ P_i. L'indipendenza su Q delle colonne è ricontrollata con minori modulari non nulli. Sia L_T il modulo generato, nelle coordinate P_i, dalle contrazioni del tensore rispetto al modo omesso.

Sul certificato A33, i profili dei fattori ciclici di (L₀+L_T)/L₀ sono:

| Modo omesso | ordine 9 | ordine 3 | generatori minimi | log₃ ordine |
|---|---:|---:|---:|---:|
| A | 2 | 8 | **10** | 12 |
| B | 3 | 12 | **15** | 18 |
| C | 2 | 11 | **13** | 15 |

Calcolo di A37: eliminazione di unità mod 9 e, separatamente, rango mod 3 seguito da correzione di Bockstein sul nucleo (`H=9·M`; ridurre Hx/3 nel conucleo mod 3). Una decomposizione integrale tutta nello stesso E deve aggiungere almeno 10/15/13 direzioni primitive proiettate fuori da L₀: ciascuna direzione aggiunge al più un generatore ciclico e un sottogruppo di un gruppo abeliano finito a k generatori ne richiede al più k.

## Fino a quattro colonne

A38 enumera i supporti ammissibili per Sylvester. Per s colonne con tutti i coefficienti non nulli, una combinazione a rango uno richiede che la somma dei ranghi dei due fattori sia ≤s+1. Copriamo le classi con un fattore comune e tutti gli altri supporti di 3 o 4 ammessi: risultano 45, 57, 18 supporti totali sui tre modi. Si sovraconta aggiungendo **tutto** il reticolo saturo dello span di ogni supporto, perfino matrici di rango più alto. Nessun supporto aggiunge direzioni a L₀. I conti coincidono a 65521 e 65537 nella selezione razionale. La saturazione a 3 è calcolata come duale del reticolo delle righe, con eliminazione locale dalla minima valutazione.

## Estensione a cinque colonne

Un punto integrale proiettato z=Σγ_i P_i fuori da L₀ induce una relazione mod 3 fra le colonne primitively normalizzate: basta moltiplicare per la potenza minima di 3 che renda tutti i γ_i interi 3-adici. Il supporto della relazione residua, anche se più piccolo di quello di z, contiene un circuito minimale. A39 enumera tutti i circuiti mod 3 di cardinalità fino a cinque: per Sylvester mod 3 uno dei lati ha rango ≤2; con esattamente due direzioni indipendenti in quel lato, la relazione si separa e non è minimale. Bastano quindi classi a una direzione e rette proiettive in F₃ con almeno tre direzioni. I circuiti sono 17, 29, 47 nei tre modi.

A40 completa ogni circuito al supporto esatto di 5 colonne, conservando tutti e soli i predicati necessari sui ranghi. Una compressione lineare mod p può solo sottostimare i ranghi razionali; anche così non rimane alcun completamento con somma ≤6. L'esclusione vale quindi su Q senza assumere che la compressione sia iniettiva sull'intero spazio. Conseguenza: ogni prodotto di rango uno in E su al più cinque colonne e intero a 3 appartiene già a L₀. Per una reparametrizzazione intera nello stesso E, occorrono **almeno 10 / 15 / 13 direzioni primitive con supporto almeno sei** rispettivamente. Cambiare E o concatenare mosse le cui direzioni finali hanno supporti larghi non è escluso. Nessun lower bound globale sul rango matriciale, né sull'esistenza del 313 intero.

## Prossimo tentativo costruttivo

Se un supporto di s colonne satura Sylvester (r_B+r_C=s+1), il riordinamento in coordinate reciproche trasforma la ricerca non lineare di un prodotto di rango uno in un sistema lineare: x_i=1/γ_i e `Σ_i x_i u_i v_i=0` per ogni u in ker(B), v in ker(C). La condizione è esatta: `diag(x) ker(C)⊂ row(B)`, e la dimensione del nucleo satura quella richiesta. Serve x con tutte le coordinate non nulle. Strada: cercare circuiti mod 3 di taglia sei, completare i circuiti più corti e risolvere questi sistemi lineari su supporti compatibili; ricostruire poi un nuovo prodotto primitivo fuori dal reticolo. Nessun nuovo rango o nuovo integrale implicito in questa proposta.

Artefatti: `FMM-A37-313-fixed-projection-lattice.json`, `FMM-A38-small-support-lattice*.json`, `FMM-A39-mod3-circuits-support5.json`, `FMM-A40-support5-tight-poles*.json`. A13 e tentativi parziali di crop non fanno parte del certificato.
