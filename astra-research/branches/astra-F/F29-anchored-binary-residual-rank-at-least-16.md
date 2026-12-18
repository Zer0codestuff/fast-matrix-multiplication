# FMM-F29. Il residuo binario con 32 ancoraggi ha rango almeno 16

**Enunciato.** I residui 8×8×8 binari `201` e `canonical` di F08/F12 hanno rango in [16,17]. L'estremo superiore usa la fattorizzazione nota da 17 prodotti. Il lower bound migliora F10 ed è un'affermazione su questi residui, non sul rango globale di M₄ senza ancoraggi. Non decide se 48 prodotti binari o integrali esistano mantenendo gli ancoraggi.

**Riduzione.** Per F10/F12 ogni candidato di rango al più 15 ha un chart con slice invertibile leggera C=4 o7, esattamente otto prodotti attivi. Sia W il pencil in dimensione 8 dopo normalizzazione della slice leggera a I. Gli otto prodotti attivi hanno basi duali A/B e generano l'algebra D delle diagonali in quella base. La chiusura esatta in F26 esclude dim(D+W)≤14 per ≤16 prodotti, perciò D∩W = span(I). La mappa lineare delle forme C verso W è iniettiva; chi annulla tutti gli inattivi cade in D∩W. Dunque l'annullatore degli inattivi è esattamente la retta generata dalla forma leggera, ossia i fattori C inattivi generano uno span di dimensione sette.

Con al più 15 prodotti restano allora precisamente sette inattivi, indipendenti nel modo C. Nelle basi duali della forma leggera e delle sette direzioni del quoziente, ciascuna delle sette contrazioni si scrive M_q=P_q+R_q: un idempotente della stessa algebra D e un unico dyad nonzero. Sostituire q con q+light aggiunge I e preserva idempotenza e tutte le commutazioni. È quindi necessario trovare **sette direzioni indipendenti modulo light**, ognuna dotata di un dyad tale che i sette proiettori risultanti commutino due a due. Al contrario una tale base consente la ricostruzione esplicita: diagonalizzazione simultanea (idempotenti split su F₂), ottetto attivo ricavato dai coefficienti diagonali, sette inattivi isolati dalle basi duali C.

**Verifica finita.** Rappresentiamo i 127 elementi nonzero del quoziente con `min(q,q xor light)`. Per ciascuno per cui i lower bound di F27 non escludono distanza ≤1 si provano tutti i 255×255 dyad binari nonzero. Si costruisce il grafo esatto in cui ogni nodo è una direzione con il suo idempotente, e due nodi sono adiacenti se le direzioni differiscono e gli idempotenti commutano. La DFS esaustiva mantiene il rango delle direzioni modulo light; i soli tagli sono il grado minimo, il rango di tutte le direzioni disponibili e una colorazione greedy (upper bound sulla clique). Questi non possono rimuovere una base indipendente.

| light | direzioni con dyad | nodi | archi | clique indipendente 7 |
|--:|--:|--:|--:|:--|
| 4 | 24 | 16.560 | 106.320 | nessuna |
| 7 | 36 | 9.794 | 14.248 | nessuna |

Replay in `astra-F` (F26 completa il prerequisito):
```sh
clang++ -O3 -std=c++17 rank48-public/residual_rank15_idempotent_clique.cpp -o rank48-public/residual_rank15_idempotent_clique.run
for m in 4 7; do
  awk -v m="$m" '$1==m' rank48-public/residual_light_idempotent_distance_201.in | rank48-public/residual_rank15_idempotent_clique.run 7
done
```
