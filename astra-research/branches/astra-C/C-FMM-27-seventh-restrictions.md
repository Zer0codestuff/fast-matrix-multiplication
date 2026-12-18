# C-FMM-27 · Settima restrizione su due assi

Dagli schemi razionali C26 già verificati si mantiene un'ulteriore restrizione di spazio. La coordinata viene soppressa in una gamba e completata mediante una funzione lineare libera nell'altra: si scelgono i pivot dapprima fra i prodotti morti per la soppressione diretta, poi si massimizza il numero di ulteriori fattori che si annullano. La selezione è modulare, ma estensione, denominatori e tensor equality del file completo sono controllati esattamente.

| Formato canonico | Rango | Precedente cap64 già con C26 | Delta | File |
|---|---:|---:|---:|---|
| 31×38×38 | 21.750 | 21.799 | −49 | `31x38x38_m21750_C22_seventh-0-16-row_Q.txt.gz` |
| 33×40×40 | 25.218 | 25.309 | −91 | `33x40x40_m25218_C22_seventh-0-17-row_Q.txt.gz` |
| 34×39×40 | 25.207 | 25.269 | −62 | `39x40x34_m25207_C22_seventh-1-22-row_Q.txt.gz` (permutazione ciclica) |

- N38, 31×38×38: `30a53904fe5a8176a1fe2b8e804e18d842051835f6d87d334cbe65d6888e48d3`, 2.003.815.696 coefficienti Brent.
- N40, 33×40×40: `04d35a630f233c8aa001d8a9d2210129d0431e6910f5d05e7f26cdf41dfb915e`, 2.787.840.000 coefficienti Brent.
- N40, 34×39×40: `78574c2db34c9c5dba37311bc950a2bd8aa4656f1423781f274d2fea4b413eef`, 2.813.241.600 coefficienti Brent.

Sono digest SHA-256 non compressi. Tutti i verificatori registrano zero violazioni e tre prove a blocchi; log `C-FMM-27-seventh-N*-verification.jsonl`. `C-FMM-27-seventh-cap64-allranks.json`: aggiungere questi tre certificati alla chiusura del confronto fissato cap64 + C26 modifica precisamente questi tre formati. Nessun aggiornamento di esponente o priorità oltre allo snapshot fissato è implicito.

Il settimo taglio omogeneo rimuove la riga `(1,1)` della gamba A nel sorgente, ossia la coordinata `d−3` nei file C26. Il settimo taglio misto rimuove la riga `(1,2)` di B, coordinata `d+2` prima della restrizione di quest'altra contrazione. Le liste di pivot agli estremi N38, N40 hanno gli stessi tipi orbitali; nel caso misto uno dei dodici nuovi fattori dei pencil C26 è un pivot, nel caso omogeneo no. Il passo per un teorema uniforme consiste nel certificarne determinanti e zeri su Q(d−6); i risultati numerici non sono da soli quella prova.

## Due famiglie uniformi certificate

Per `N=2d`, `d≥11`, con `R=R_LITA(N)`:

- **Omogenea:** `R_Q(⟨N−7,N,N⟩) ≤ R−54d−66`. I determinanti sui sottospazi orbitari sono `−(m+2)(m+4)^3` e `1` (`m=d−6`); il conteggio dopo aver applicato esattamente il completamento sui rappresentanti è `(8m³+180m²+1168m+2070)/3`. `C-FMM-27-symbolic-seventh.json` contiene i tipi di pivot e le orbite eliminate. Si contano al massimo tutti e dodici i prodotti nuovi dei tre pencil C26, poiché nessuno di essi è necessario come pivot in questo caso.
- **Mista:** `R_Q(⟨N−6,N−1,N⟩) ≤ R−57d−17`. I blocchi pivot hanno determinanti `1,1`. Il solo pivot fresco appartiene al pencil r=2, all'autovalore semplice 0. Si ricostruisce il suo fattore B scegliendo una riga di kernel sinistro di `N`, moltiplicandola per `M+N`; ciò dà il covettore sinistro di `(M+N)⁻¹N` ad autovalore 0 e l'ordine del fattore nel cambio di base. La scelta è senza zeri/poli per interi `m≥5`. Tale prodotto viene annullato come pivot, perciò si contano al più undici prodotti freschi, e gli altri si contano per orbite su Q(m). `C-FMM-27-symbolic-seventh-mixed.json`: `(8m³+180m²+1159m+2163)/3`.

La chiusura cap64 delle due formule aggiunge 11 formati cambiati rispetto alla chiusura dopo C26; 3 erano già migliorati come derivati di C26. L'unione rispetto alla baseline comune è **32 formati distinti** (22 di famiglia, 10 derivati), nello scope fissato Q/Z + E12–E16+C17. `C-FMM-27-seventh-uniform-mixed-cap64-allranks.json`. Anche queste formule sono upper bound di rango, non cambi di esponente.
