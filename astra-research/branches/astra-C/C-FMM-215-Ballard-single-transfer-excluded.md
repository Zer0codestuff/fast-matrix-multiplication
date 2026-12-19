# C-FMM-215 · Tutti i nove trasferimenti di un prodotto nel taglio Ballard esclusi
 
Dopo C196, C202 e C205, mancava solo il trasferimento del primo cubo da T₁ a T₂ del taglio Ballard (arXiv:1801.00843, Remark 5.5). Il nuovo blocco **T₂+cubo 0 ha rango ordinario 13 esatto in caratteristica zero**. L'altra direzione era tutta esclusa; **nove tipi modulo rotazione su nove esclusi**, anche consentendo di ricomprimere entrambi i nuovi blocchi separatamente. Infatti C195 e C188 provano che i blocchi originali hanno rango esatto 11 e 12, pari al numero dei loro prodotti: rimuovere un termine da una decomposizione minima abbassa il rango esattamente di 1 (subadditività e formula esplicita), perciò il blocco cedente non ha ulteriori risparmi. Non esclude scambi, trasferimenti multipli, nuovi tagli o il rank22 generale.
 
## Certificato
 
In basi razionali concise verificate, un'ipotetica formula con ≤12 prodotti del tensore 8×8×8 deve avere due primi fattori con proiezioni indipendenti sulle coordinate [2,6]. Il loro piano è un grafico 6×2; quozientando cadono due prodotti e restano ≤10. Per ora osserva cinque righe [0,1,3,5,7] del quoziente, con dieci parametri x₀,…,x₉ (ordinati per riga). Il Koszul p=2 avrebbe rango ≤60; i 59 pivot costanti verificati lasciano un residuo necessariamente di rango ≤1.
 
Quattro suoi minori 2×2, a segno, sono `x3²`, `x1²+x1x3`, `(x6−x8)²`, `(x7−x9)²`. Dopo le sostituzioni così forzate, altri sei minori valgono a segno `(x5−1)²`, `x5(x9+1)`, `x4*x5`, `x2*x9²`, `x0*x9²−x5*x9`, `x8²*x9²`. Ne seguono direttamente le cinque righe del grafico `(-1,0),(0,0),(0,1),(0,-1),(0,-1)`. Non occorre il Gröbner esplorativo.
 
Sul quoziente intero a sei righe, che lascia liberi solo i due coefficienti della riga 4, il Koszul p=2 ha ancora 101 pivot tutti costanti, prodotto **1**, indipendenti dai due coefficienti. Il rango ipotetico ≤10 darebbe al più 10·C(5,2)=100. Contraddizione.
 
Il certificato indipendente C215 ricostruisce tutto dalle forme e dalle basi, verifica concisione, 59+101 pivot e i dieci minori con esatti razionali/polinomi. Riproduzione: `fmm_Ballard_cube0_forced_audit.py --out C-FMM-215-Ballard-reallocation-cube0-independent-audit.json`. Procedura per rango ordinario, non border rank. La scansione dei trasferimenti di due termini C210 è separata e ancora incompleta come prova.
