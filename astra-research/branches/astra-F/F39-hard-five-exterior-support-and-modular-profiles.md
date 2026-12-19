# FMM-F39. Vincoli esatti di supporto nel nucleo con cinque rilasci

Questo certificato riguarda la fibra binaria hard-five DPS201 con rilasci `[0,1,2,20,28]` (F34). Scriviamo il residuo come (T+G₀ + G₁ + G₂ + G₃ + G₄) con T nel cubo nativo (8^3), di rango binario **17** (F30). Le immersioni compresse hanno dimensioni (11^3), con quoziente esterno di dimensione 3 in ciascun modo. Una decomposizione candidata a 21 prodotti darebbe 48 moltiplicazioni ambientali contando le 27 ancore mantenute. Non si presume l'esistenza di tale decomposizione.

## Due restrizioni necessarie

1. **Almeno 8 addendi visibili nel quoziente esterno, in ciascun modo.** “Visibile” significa che il fattore di quel modo ha proiezione nonzero nel quoziente modulo il nativo. Per il modo C le tre fette esterne sono note, poiché T è interamente nativo. La somma delle tre ha rango matriciale 5, quindi servono almeno cinque addendi. Per 5, 6 e 7, il modello SAT con ricostruzione delle tre fette e vincoli di incompatibilità di proiezione è UNSAT con prove DRAT verificate. Per 8 il modello necessario è invece SAT: verifica le tre fette ma non decompone il tensore residuo completo.
2. **La contrazione esterna pura di rango uno in ciascun modo attiva 1 o almeno 3 prodotti, mai esattamente 2.** I covettori binari nel chart originale sono `512,256,1024` rispettivamente in A,B,C; in C solo G₂ ha contributo. Tutti gli altri covettori esterni nonzero hanno rango maggiore di uno. La contrazione nulla non è possibile perché il bersaglio è di rango uno.

Per trasportare fra i modi, le cinque colonne vecchie sono indipendenti in ciascuno spazio pieno; il file `residual_release5_old5_mode_projection_transports.json` registra, per ciascuna permutazione degli assi, una permutazione comune delle cinque colonne che trasporta i tre sottospazi di relazioni esterne. Questo identifica le colonne attraverso isomorfismi lineari binari che preservano il sottospazio nativo: costruire prima sulle cinque colonne, poi estendere sulla parte nativa e completare una base. Gli isomorfismi non devono preservare T come tensore; ne preservano il rango 17 e i certificati usano solo quel rango e le cinque colonne.

## Certificati riproducibili

Per il punto 1 la decomposizione è binaria minima se esiste, poiché F34 dà rango ≥21; dunque i prodotti nonnulli hanno coppie AB distinte (altrimenti si fondono). Si impongono equazioni tensoriali complete delle tre fette (11 ×  11), ordinamento, e per ciascuna delle sette contrazioni esterne i vincoli di rango e di span quando si raggiunge esattamente il rango della matrice. Si enumerano 99 politiche AB di proiezione ammesse sui vecchi addendi: ogni coppia di sottoinsiemi disgiunti di cinque candidati, assegnati ad A o B, deve esibire almeno una relazione esterna che non coincide nella parte nativa con il corrispondente span dei vecchi assegnati. Senza questa violazione le due proiezioni nominative si possono estendere in modo da uccidere cinque vecchi e cinque candidati lasciando T fisso, cioè esibendo rango ≤16, assurdo. I vecchi assegnati a C sono indipendenti e vi si annullano con una scelta indipendente (nessun candidato scelto è assegnato a C).

Per il punto 2, nel modo C l'ipotesi di due addendi attivi forza la somma di due dyad AB nonzero ad avere rango uno. I dyad condividono quindi un fattore A o B, necessariamente quello corrispondente di G₂, e la somma dei fattori opposti è il fattore opposto di G₂. Enumeriamo in ciascuno dei due casi (8 × 4 × 4 = 128) etichette esterne: un fattore opposto libero nella F₂³ e due etichette C con l'ultima coordinata pari a uno. Scelto il modo del fattore condiviso, imponiamo che la proiezione uccida il fattore completo comune e contraiamo la sua direzione esterna nel matroide di quel modo. I cinque vecchi restano indipendenti nell'unione contratta (si verifica enumerando le 243 assegnazioni di modo). Lasciamo fuori i due candidati già annullati. È sufficiente rango 8 dell'unione contratta, per avere altri tre candidati oltre ai cinque vecchi e così annullare cinque candidati totali.

In dettaglio, una deficienza di rango 8 esige sottospazi esterni (U_A,U_B,U_C), con la direzione comune contenuta nel modo contratto, tali che

      e_{old}(U)+e_{cand}(U)+Σₘ dim Uₘ− 1 ≤ 7 .

Qui (e) conta gli elementi con almeno un fattore fuori dal rispettivo (U_m). Nel quoziente per (U_A ⊗  U_B ⊗  U_C), il tensore dei cinque addendi vecchi meno i due candidati già annullati deve essere somma di al più (8-Σₘ dim Uₘ-e_{old}) prodotti immagine. Sette contrazioni esterne per modo, e la distanza **esatta** nel dizionario di prodotti proiettati per i casi non chiusi dai ranghi, escludono ogni singola deficienza in tutti i 256 tipi.

Se invece una contrazione pura ha supporto esattamente uno, quel candidato ha i due fattori trasversali identici a quelli dell'ancora corrispondente. Se più modi sono stretti, i corrispondenti addendi sono distinti: altrimenti il terzo fattore coinciderebbe con quello di due vecchi indipendenti. Il test condizionale sviluppato per tali profili non li esclude. Si possono però fissare posti canonici nella ricerca, mettere a unità quei fattori e richiedere supporto almeno tre negli altri modi.

## Replay e limiti

```sh
python3 -B rank48-public/residual_release5_rank1_contraction_support.py
python3 -B rank48-public/residual_release5_rank1_multi_conditional.py
python3 -B rank48-public/residual_release5_small_visible_sat.py 5
python3 -B rank48-public/residual_release5_small_visible_sat.py 6
python3 -B rank48-public/residual_release5_small_visible_sat.py 7
python3 -B rank48-public/residual_release5_small_visible_sat.py 8
```

Per ricontrollare le prove già salvate, decomprimere i corrispondenti `proofs/hard5_small_visible_C_{5,6,7}.cnf.gz` e `.bdrat.gz` e passare i due file a `proofs/drat-trim.run <formula> <prova> -i -w`. I tre log indipendenti contengono `s VERIFIED`. I risultati modulari dal chart saturo intero usano il trasporto esplicito dei covettori e l'opzione `--f39 [--outer-profile 0..7]`; una soluzione mod 2/4, un timeout o un modello per le sole fette esterne **non** costituiscono un rango 48 su ℤ.

**Estensione dopo F40.** Se la contrazione rank-uno ha supporto largo (≥5), il modello necessario con esattamente **8** visibili è anch'esso UNSAT, con il certificato verificato `proofs/hard5_small_visible_C_8_wide.check.log`. Dunque in ciascun modo con 8 visibili il supporto rank-uno deve essere esattamente uno; un modo largo richiede almeno 9 visibili. Il modello per 8 visibili senza il vincolo largo ha invece un testimone per le sole fette. Replay: `python3 -B rank48-public/residual_release5_small_visible_sat.py 8 750000 wide`.
