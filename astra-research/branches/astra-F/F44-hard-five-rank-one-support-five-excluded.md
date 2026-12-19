# FMM-F44. Nella fibra hard-five anche il supporto 5 è impossibile per la contrazione leggera

**Teorema nel nucleo DPS201 sui cinque rilasci [0,1,2,20,28].** In qualunque candidata decomposizione binaria a 21, la contrazione esterna pura di rango uno in ciascun modo ha supporto **1 oppure ≥6**. F39/F40 escludevano 2, 3 e 4; qui si esclude 5. Con F39, un modo con 8 soli prodotti visibili è necessariamente singleton; altrimenti almeno 9 sono visibili. Non è stato deciso se il rango residuo sia 21 o 22.

Scriviamo le due marginali della contrazione come span dei cinque vettori A, B rispettivamente, e indichiamo le dimensioni con rA,rB. Per la legge di Sylvester, rA+rB≤6. Se una dimensione è 1, i cinque candidati condividono in quel modo lo stesso vettore completo del vecchio termine che produce la contrazione, di etichetta esterna nonzero. Possiamo uccidere il vecchio termine e tutti e cinque i candidati imponendo una sola direzione esterna. Gli altri quattro vecchi si possono annullare indipendentemente: se contraiamo in A assegnare i vecchi [0,1] ad A e [3,4] a B; se contraiamo in B assegnare [0,1,3] ad A e [4] a C. Entrambe le partizioni verificano l'indipendenza nel chart di F39. Ciò darebbe rango al più 16 nel nativo.

Se rA,rB≥2, a meno di scambio A/B rimangono i quattro tipi della tabella. Lo scambio è uno dei trasporti certificati di F39, che permuta i vecchi conservando la relazione tra nativo ed esterno e mantiene l'ancora singola del modo C. Si applica esattamente il certificatore F40: forma astratta per gli spazi delle righe, mappe esterne dei due marginali, fusione dei prodotti quotati coi due fattori uguali, e poi eventuale contrazione C delle somme dei gruppi fusi. Per ciascun profilo si dimostra il rango necessario di unione del matroide mediante limiti di contrazione e dizionario finito di dyad proiettati.

| rA,rB | Forme astratte | Profili esterni canonici | Restanti dopo AB | Restanti dopo ABC |
|---|---:|---:|---:|---:|
| 2,2 | 4 | 147.456 | 0 | 0 |
| 3,2 | 17 | 3.375.872 | 640 | 0 |
| 3,3 | 14 | 13.489.536 | 57.200 | 0 |
| 4,2 | 8 | 4.012.288 | 7.920 | 0 |
| Totale | 43 | 21.025.152 | 65.760 | 0 |

## Replay locale

    cd astra-research/branches/astra-F/rank48-public
    for i in 53 61 70 71; do
      python3 -B residual_release5_rank1_short_abstract.py 5 --index "$i"
    done
    for d in 32 33 42; do
      python3 -B residual_release5_rank1_short_abstract.py 5 --dims "$d"
      python3 -B residual_release5_rank1_short_abstract.py 5 --dims "$d" --follow
    done

Il limite di supporto è un taglio necessario per la ricerca su Z via riduzione mod2. Non trasforma un candidato mod2/mod4 in un algoritmo intero.

## Estensione strutturale: una contrazione larga usa marginali con somma dei ranghi ≥6

Le marginali dei prodotti attivi in una contrazione di supporto w≥6 non possono avere dimensione 1, con la stessa proiezione del teorema precedente. Se entrambe sono di dimensione 2, le coppie AB sono distinte e appartengono a 3×3 possibili coppie nonzero. Sceglierne nove darebbe somma zero. I supporti 6, 7 e 8 sono tutti esclusi: rispettivamente 262.144, 524.288 e 1.048.576 profili esterni canonici, nessun residuo dopo le fusioni AB.

Restano, per una somma <6, i marginali di dimensioni (3,2) o (2,3). Si scambiano A e B come in F39. Se l'applicazione esterna è iniettiva su una marginale, si può annullare interamente quel lato e contemporaneamente i cinque vecchi negli altri due modi, impossibile per w≥6 (ultimo vincolo di F43). Quindi le dimensioni esterne sono (2,1) o (1,1) (sono entrambe nonzero perché devono contenere il fattore del bersaglio). Nel caso (2,1), annulliamo sottospazi marginali completi orientati su quelle due immagini esterne; le rimanenti dimensioni nei due modi sono (1,1), quindi le coppie AB fuse dei w nominati più il vecchio termine spostato formano al più un solo gruppo. Nel caso (1,1) rimangono dimensioni (2,1), quindi al più tre gruppi. Nei due casi gli altri quattro vecchi sono annullabili indipendentemente da quelle direzioni: si verifica per la retta esterna contenente 4 in B e la retta o i tre piani contenenti 4 in A, con rispettivamente 14,4,6,9 assegnazioni di modo compatibili. Il guadagno netto è dunque almeno w−1 o w−3; quando raggiunge cinque basta a contraddire F30. Rimangono solo (1,1) esterno a supporto 6 e 7: 39 e 75 forme, 604.560 e 5.018.688 profili, tutti chiusi dal certificato esatto AB. Quindi una contrazione larga in ogni caso ha somma dei ranghi marginali almeno sei.

Replay aggiuntivo:
    for w in 6 7 8; do
      python3 -B rank48-public/residual_release5_rank1_short_abstract.py "$w" --rank22
    done
    for w in 6 7; do
      python3 -B rank48-public/residual_release5_rank1_short_abstract.py "$w" --rank32
    done
