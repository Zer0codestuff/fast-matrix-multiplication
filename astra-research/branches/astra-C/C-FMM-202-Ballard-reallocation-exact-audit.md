# C-FMM-202 · Tre nuovi casi del taglio Ballard: rango ordinario 12
Per il taglio S2fix di Ballard et al. (arXiv:1801.00843, Remark 5.5) siano T₁ i termini con ID 0–10 e T₂ il complemento (11–22) nell'ordine fissato nel codice. C195 dimostrava r(T₁)=11, r(T₂)=12. C196 ha enumerato gli spostamenti di un termine semplice fra i blocchi, modulo la rotazione simultanea: i quattro tipi di T₂ possono essere spostati in T₁ (ID 11,12,13,14); da T₁ a T₂ i tipi sono i due cubi e le prime tre orbite. Quattro di questi ultimi cinque erano già esclusi dalla disuguaglianza Koszul esatta su interi, con rango modulare come testimone di minore nonzero in caratteristica zero. Il quinto è il cubo 0.
 
Per **T₁ + singolo termine 12, 13 o 14** si ha ora **rango ordinario 12**. I tre certificati indipendenti C202 hanno minori costanti di valutazione:
 
| ID aggiunto | Modo eliminato (indici da 0) | Coordinate della carta | # fattori annullati | Minore Koszul p=3 |
|---:|---:|---|---:|---|
| 12 | 0 | 2,5 | 2 | 181×181, det 1 |
| 13 | 1 | 2 | 1 | 201×201, det −1 |
| 14 | 0 | 2,5 | 2 | 181×181, det −1 |
 
Ogni modo è in supporto conciso, verificato con i flattening esatti. Se vi fosse una decomposizione di al più 11, le proiezioni delle sue forme sulle coordinate indicate genererebbero lo spazio 1D o 2D: si estraggono dunque 1 o 2 fattori con proiezioni indipendenti. Il quoziente lungo il loro span (grafico parametrico sui sette altri indici) li annulla, lasciando al più 10 o 9. Il Koszul p=3, con spazio d'ingresso dimensione 7, ha rango al più 20 per termine e dunque ≤200 o ≤180, contro il minore costante esatto. L'upper bound 12 è il conteggio della somma di termini data. Argomento per rango ordinario, non border rank, e solo per queste scelte del taglio.
 
L'audit ricostruisce solo i tre minori scelti, da lista di fattori e basi razionali, riconta supporto e rango dei flattening e calcola tutti i pivot con frazioni e polinomi esatti. Riproduzione: `fmm_Ballard_split_reallocation_uniform.py --out C-FMM-199-Ballard-reallocation-uniform-substitution.json --tries 3 --drop 2,1,3,4 --dim 7,5,3`; `fmm_Ballard_split_reallocation_audit.py --out C-FMM-202-Ballard-reallocation-exact-audit.json`. Restano esattamente due tipi per questa pista: T₁ + 11 e T₂ + 0. Nessuna conclusione per altri tagli o rango22 in generale.
