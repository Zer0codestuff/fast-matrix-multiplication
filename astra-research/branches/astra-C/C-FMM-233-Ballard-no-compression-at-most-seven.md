# C-FMM-233 · Nessuna ricompressione fino a sette prodotti nella formula Ballard
 
Estensione di C229: tutti i sottoinsiemi nonvuoti da 1 a 7 prodotti della formula S2fix di Ballard, in tutto **390.655**, hanno rango ordinario pari alla cardinalità in caratteristica zero.
 
Per settuple, C221 copre scelta con ≤1 termine da un blocco; la scansione esatta C223 riduce le altre ai 9.139 tipi con flattening <7 in tutti i modi, modulo rotazione. C227 (Koszul modulo 65521, 1 prova per proiezione) ne esclude 9.122. Ciascuno dei 17 residui ha una gamba di dimensione6. Un ipotetico rank6 in questa gamba implicherebbe che lo spazio 6D delle slice ammette una base di matrici di rango1, dalle forme duali a una base di fattori. Invece, nel pencil simbolico di ogni caso vale
`L(a)^2 = Σ_j c_j det(M(a)[I_j,J_j])`
con L nonzero lineare, minori 2×2 e al più sette addendi. Tutte le matrici di rango1 appartengono dunque all'iperpiano L=0 e non generano lo spazio 6D. I predetti 17 certificati sono ricalcolati simbolicamente da zero in C233, ignorando il Gröbner esplorativo C230.
 
Prova: C223+C227+C232, replica indipendente dei 17 cert via `fmm_Ballard_rankone_span_power_audit.py --source C-FMM-232-Ballard-seven-minor-powers.json --koszul C-FMM-227-Ballard-matroid-koszul-seven.json --out C-FMM-233-Ballard-seven-indep-audit.json`.
 
Una ricompressione effettiva 23→22 di **una singola sottosomma** della formula data richiede almeno otto prodotti. Non esclude trasformazioni più generali o un rank22 indipendente. C231 (ottuple) è un calcolo separato ancora aperto.
