# FMM-F30. Rango binario esatto del residuo con 32 ancoraggi: 17

**Risultato:** i residui binari `DPS201` e `canonical` di F08/F12 hanno rango **esattamente 17**. Per DPS201, mantenendo i 32 prodotti nativi letteralmente fissi, il numero minimo di prodotti ambientali è **49** sia su F₂ sia su Z (più in generale su qualunque anello di coefficienti che ammetta la riduzione prevista a F₂, per esempio i razionali con denominatore dispari). Il minimo superiore è lo schema intero verificato in F21; il lower bound integrale segue per riduzione mod 2 e proiezioni lineari nei tre spazi residuali. Un 48 razionale è già noto con gli stessi 32 ancoraggi (F07/F08: 16 termini di denominatore 4); il risultato separa esattamente il caso integrale e 2-locale dal 48 razionale noto, e non vale senza mantenere gli ancoraggi. Per F24, in un eventuale 48 binario DPS201 si dovrebbero modificare almeno quattro dei 32 ancoraggi; con esattamente quattro rilasci resta una sola orbita, tuttora aperta.

## Riduzione esatta del rango 16

I candidati di rango 16 hanno un ottetto leggero con forma di contrazione ℓ=4 o7 (F10/F12). Usiamo la stessa normalizzazione di F26 (M_ℓ=I). F26 esclude dim(D+W)<15 e F29 esclude rango≤15. Pertanto gli otto fattori C inattivi devono avere rango esattamente sette: l'annullatore è span(ℓ), perché D∩W sono solo gli scalari. Sia l in [2,8] la lunghezza dell'unica relazione lineare degli otto fattori C. Si sceglie in quella relazione un termine come **ancora** col dyad AB nonzero S. I rimanenti sette C sono una base per l'iperpiano annullato da ℓ. Nelle loro forme duali q modulo ℓ, esattamente d=l−1 sono valutate 1 sull'ancora; le altre 7−d sono valutate 0. Le contrazioni si scrivono quindi

- M(q) = P(q)+S+R(q) nelle d direzioni doppie,
- M(q) = P(q)+R(q) nelle 7−d direzioni singole,

con R(q) dyad nonzero, i P(q) idempotenti tutti commutanti, e sette direzioni indipendenti modulo ℓ. È lecito anche imporre dyad inattivi tutti distinti: due AB identici si combinerebbero sommando i loro C, producendo una fattorizzazione con ≤15 prodotti. Per lo stesso motivo, in una direzione doppia M(q)+P(q) non può essere zero. Viceversa una famiglia come sopra ricostruirebbe la decomposizione, usando basi duali in C e una base comune di eigenvectors degli idempotenti per gli otto attivi. Sostituire q con q+ℓ aggiunge I e preserva tutti i requisiti. Nessun termine è presunto congelato nel residuo.

Le clique di soli singleton hanno massimo esatto tre per ℓ=4 e quattro per ℓ=7 (log `residual_rank15_idempotent_clique_201_{4,7}_goal*.log`). Restano d=4,5,6,7 e d=3,4,5,6,7 rispettivamente. Le isometrie binarie ambientali già verificate che stabilizzano ℓ agiscono sul dyad normalizzato S per similitudine, riducendo i 65.025 dyad a **1.527** e **16.425** ancore rispettivamente.

## Censimento indipendente degli idempotenti possibili

Per ogni q, ogni candidato idempotente P con rango(M(q)+P)=2 è individuato dal sottospazio U=ker(M(q)+P) di dimensione sei. Un tale P estende il valore di M su U esattamente quando lo spazio immagine di P include X=M(U) e il suo kernel include Y=(I+M)(U). Necessariamente X∩Y=0 e X+Y contiene U. Se c=8−dimX−dimY, il quoziente ha al più due dimensioni. Per ogni coppia complementare nel quoziente, estendiamo i due spazi scegliendo tutti i grafi verso il sottospazio fisso opposto (X verso Y e viceversa). Questo produce esattamente tutte le estensioni, trattenendo quelle di rango-differenza 2; nessuna duplicazione è possibile perché ogni P a distanza 2 ha un solo U. A distanza 1 il generatore usa l'enumerazione diretta dei 65.025 dyad.

Il secondo programma enumera U indipendentemente come kernel delle 10.795 coppie duali canoniche di rango due. Valida **ogni** record (distanza e idempotenza), non ammette duplicati, e riconta separatamente ogni sezione: ponendo a=dimX, b=dimY, la somma sulle estensioni complementari di ciascun U è 1 per c=0, 2^a+2^b per c=1, 2^(2a)+2^(2b)+6·2^(a+b) per c=2. Al totale si sottraggono 10.795 per l'eventuale P=M, e 127 per ogni P con rango-differenza 1. Le tabelle complete danno rispettivamente **16.560 e 9.794** idempotenti a distanza 1, **3.496.824 e 2.175.408** a distanza 2.

Per costruire le direzioni doppie, ogni errore di rango 2 ha esattamente sei split ordinati in due dyad, perché la coppia delle loro colonne genera una base del suo piano immagine. Un errore nonzero di rango 1 ha 508 split ordinati: i due fattori condividono la direzione A o B, e in ciascun caso il primo fattore nell'altra modalità è diverso da zero e dal fattore dell'errore. Gli split vengono indicizzati per la loro possibile ancora. Per ciascuna ancora si esplorano le clique di idempotenti compatibili con q indipendenti, prima d doubletons e poi 7−d singletons. Il grado minimo e la colorazione greedy danno upper bound combinatori; il rango delle direzioni rimanenti dà l'altro upper bound. Nella transizione si verifica anche che non si ripeta nessun dyad AB tra i due tipi.

| ℓ | d | clique doppie indipendenti raggiunte | completamenti |
|--:|--:|--:|--:|
| 4 | 4 | 60 | 0 |
| 4 | 5 | 24 | 0 |
| 4 | 6 | 0 | 0 |
| 4 | 7 | 0 | 0 |
| 7 | 3 | 149.474 | 0 |
| 7 | 4 | 8.756 | 0 |
| 7 | 5 | 210 | 0 |
| 7 | 6 | 0 | 0 |
| 7 | 7 | 0 | 0 |

## Riproduzione

Tutti i file sono locali. I risultati non fanno affidamento su un timeout o su un SAT incompleto. Inclusi i prerequisiti F26/F29 per i due chart, il replay del nucleo della ricerca è:

```sh
p=rank48-public
for exe in residual_rank16_idempotent_radius2 verify_rank16_idempotent_radius2_census residual_rank16_idempotent_common_anchor; do
  clang++ -O3 -std=c++20 "$p/$exe.cpp" -o "$p/$exe.run"
done
for a in 4 7; do
  awk -v a="$a" '$1==a' "$p/residual_light_idempotent_distance_201.in" > "$p/residual_rank16_idempotent_input_201_$a.in"
  python3 -B "$p/prepare_light_rank16_anchors.py" "$a" > "$p/residual_rank16_idempotent_anchors_201_$a.in"
  bin="$p/residual_rank16_idempotent_radius2_201_$a.bin"
  f="$p/residual_rank16_idempotent_input_201_$a.in"
  "$p/residual_rank16_idempotent_radius2.run" "$bin" < "$f"
  "$p/verify_rank16_idempotent_radius2_census.run" "$bin" < "$f"
  low=3; if [ "$a" = 4 ]; then low=4; fi
  for d in $(seq "$low" 7); do
    "$p/residual_rank16_idempotent_common_anchor.run" "$bin" "$p/residual_rank16_idempotent_anchors_201_$a.in" "$d" < "$f"
  done
done
```
