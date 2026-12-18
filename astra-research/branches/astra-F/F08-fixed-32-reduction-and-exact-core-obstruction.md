# FMM-F08. Al rango 48 con 32 termini congelati: cubo 8×8×8 e ostruzione al core noto

Partenza: le varianti DPS pubbliche `4x4x4_48_201` e `4x4x4_48_canonical` hanno 32 prodotti primitivi interi e 16 di denominatore 4. F07 dimostra che, se si sceglie un rappresentante isotopo con esattamente 16 termini non interi, sono frazionari precisamente i 16 termini con fattori matriciali di rango 2. Qui si **congelano i 32 interi nelle due basi pubblicate**; non si assume che ogni potenziale rango48 abbia tale forma.

## Riduzione esatta a 512 coefficienti interi

Sottraendo questi 32 prodotti, il residuo in ogni modalità giace in uno span razionale di dimensione 8. Si trasforma ciascuno span tramite un cambio di coordinate **unimodulare intero della modalità**: eliminazione euclidea sulle righe e memorizzazione dell'inversa. Lo span diventa le prime otto coordinate, e il sottoreticolo saturo è precisamente Z^8. I file `rank48-public/*_residual_8cube.json` salvano il residuo (512 coefficienti), le tre retrazioni intere 8×16 e le tre immersioni inverse 16×8, i 32 termini e i 16 prodotti razionali residui. Trovare una decomposizione di rango ≤16 del residuo intero è quindi equivalente a trovare uno schema ≤48 che mantenga i 32 termini fissati: si può proiettare una soluzione ambientale nel sottoreticolo oppure incorporare una soluzione ridotta.

Mod2, ciascuna delle tre famiglie di 255 slice non nulle ha distribuzione di ranghi `{4:81,5:6,6:96,8:72}` nelle due varianti. Le Koszul più forti di quelle testate danno 443/35, quindi rango almeno 13, non 16 o 17. Il centroide ha dimensione 1, dunque non c'è una scissione diretta non banale attraverso tale centroide. Una normalizzazione unitaria del prodotto su F2 non risulta associativa; questo test non è un limite di rango.

## Ostruzione per i 14 prodotti proiettati noti, anche con fattori C liberi

Nei 16 prodotti razionali residui si estraggono fattori primitivi con peso 1/4. In A e B le coordinate oltre le prime due sono pari; dopo divisione per 2, i blocchi di coda producono una decomposizione **intera di 14 termini** del sottotensore 6×6×8, con gli altri due prodotti nulli nel core. I 14 prodotti esterni A⊗B proiettati sono indipendenti mod2. Conserviamo solo queste **14 coppie A/B nelle code 6×6**; tutti i fattori C, i coefficienti delle prime due coordinate di A e B e due addendi ulteriori sono lasciati liberi. Nessun completamento mod2 con 16 prodotti esiste in questa famiglia, per entrambe le versioni.

Il certificato usa le due frontiere incrociate. Le due righe A-alta×B-bassa×C hanno rango 2 dopo quoziente per lo span delle 14 colonne basali B_bassa⊗C; lo stesso vale scambiando A e B. Ogni rango 2 è ricontrollabile con due maschere duali che annullano lo span e leggono le due righe come l'identità. Nel quoziente dello spazio 6×6 modulo i 14 prodotti A_bassa⊗B_bassa:

1. **Entrambi gli extra di sindrome zero.** Ogni extra deve toccare entrambe le frontiere per poter fornire in totale rango 2 a ciascuna. In particolare non può avere una coda nulla. Le sole matrici rank1 dello span sono esattamente le 14 già note, su 63² enumerate; ogni extra quindi scinde una coppia nativa. Per contribuire a entrambe le frontiere, le sue colonne proiettate devono stare nei rispettivi piani target e non essere nulle. Nessuna delle 14×255 scelte di un extra passa nemmeno questa condizione.
2. **Sindromi extra nonzero.** Perché la loro somma di tensori proiettati sia zero devono avere sindromi uguali e lo stesso fattore C nonzero (su F2 non ci sono altri scalari nonzero). Le coppie distinte con sindrome uguale sono 1.284. Il caso proiezioni identiche non passa il rango 2. Il rango riduce le 1.284 coppie a 416. Per ogni coppia, la sua somma di matrici di coda è nello span nativo e determina univocamente quali C dei 14 termini devono cambiare aggiungendo il fattore C comune. Per ciascuna delle 416×255 scelte, almeno una frontiera resta incompatibile già in un quoziente rilassato che permette tutte le correzioni lineari indotte. Nessuna candidatura giunge al test sui coefficienti alto×alto.

Questo spiega perché un cambio soltanto delle coordinate di bordo dei 14 prodotti non può funzionare. Non vieta rank16 cambiando una parte più grande del core e non è un lower bound per rank48 senza il vincolo dei 32 termini.

## Replay

```sh
python3 -B rank48-public/residual_eight_cube.py 4x4x4_48_201
python3 -B rank48-public/residual_eight_cube.py 4x4x4_48_canonical
python3 -B rank48-public/residual_structure.py
python3 -B rank48-public/residual_core_boundary.py
python3 -B rank48-public/fixed14_mod2_core_dual_search.py
```
Report esatti `*_residual_8cube.json`, `*_core_boundary.json`, `*_fixed14_core_binary_search.json`. F09 estende il caso `201` lasciando libera anche una coppia del core, con SAT a certificato indipendente.

## Costo di una correzione che conserva anche i fattori C del core

Se si preservano anche i 14 C primitivi interi e si ripara ciascuna frontiera separatamente, il costo è ancora maggiore. I tre coset di slice nonzero nella frontiera 2×6×8 hanno minimi di rango matriciale `(3,3,4)` in qualche ordine, verificati enumerando 4.096 elementi ciascuno. I costi di attivazione degli addendi di rango uno si sommano a due per addendo sulle tre contrazioni nonzero: meno di cinque addendi è impossibile. A cinque addendi, le tre direzioni top devono comparire nelle molteplicità 2,2,1. Il tensore di correzione in singola occorrenza contribuisce alle due slice di rango minimo 3, e annulla quella di rango minimo 4. Per ciascuno dei 13.836 sindromi rank1, si verifica esattamente se le altre due slice, dopo averne sottratto il contributo, sono entrambe somme di due sindromi rank1. Ciascuna frontiera lascia 256 candidati per la prima slice, zero per entrambe. Servono quindi **almeno sei** addendi di correzione per ciascuna frontiera. Se gli extra devono svanire individualmente nel core proiettato, ognuno può contribuire solo a una frontiera, dunque ne servono almeno 12 in totale. Il vincolo aggiuntivo sui C è essenziale e non vieta cambiamenti più generali del core.

Replay: `python3 -B rank48-public/core_boundary_rank_cost.py`, metadati dei coset `*_boundary_affine_rank_histogram.json`; `python3 -B rank48-public/prepare_boundary_five.py SCHEMA ASSE | rank48-public/boundary_exact_five.run`.
