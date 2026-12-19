# C-FMM-254 · Nessuna ricompressione fino a otto prodotti nella formula Ballard
 
Estensione di C233: **tutti gli 880.969 sottoinsiemi nonvuoti di 1–8 prodotti** della formula S2fix di Ballard hanno rango ordinario pari alla cardinalità in caratteristica zero. Il caso di taglia 8 aggiunge 490.314 sottosomme e si chiude così:
 
1. C221 esclude la distribuzione con al più un prodotto da un blocco. Nelle altre, C223 scarta tutte quelle con flattening 8 in almeno una gamba (le tre indipendenze Khatri–Rao hanno determinante 1, C229). Restano 55.659 ottuple modulo rotazione.
2. C237 esclude 55.479 delle 55.659 via Koszul esatto modulo 65521, in proiezioni di dimensione al più 9. Il calcolo C++ a pivot razionali modulo un primo certifica un minore nonzero in caratteristica zero; non si usa un residuo in virgola mobile. Restano 180 tipi distinti (lista C238).
3. Dei 180, 152 hanno una gamba di dimensione7. Rango7 obbligherebbe le slice rank1 a generare tutto lo spazio di dimensione7. In ciascuno è stata prodotta e ricostruita indipendentemente un'identità **L² = combinazione di al più 7 minori 2×2**, L lineare nonzero (C249/C251). Quindi le slice rank1 giacciono in un iperpiano.
4. Dei 28 senza una gamba di dimensione7, 27 sono chiusi da minori di Koszul uniformi dopo una o più sostituzioni (C241/C242). Per l'ultimo, [1,2,3,5,10,11,13,18], i 36 pivot costanti e cinque entrate residui lineari forzano un'unica retta; nel quoziente forzato la seconda sostituzione ha un minore costante **11×11 di determinante 1**, oltre la soglia 10. C245 ricostruisce indipendentemente tutti i pivot e le cinque entrate. È verificato anche che i 152+27+1 identificano esattamente i 180 casi C238 senza ripetizioni o omissioni.
 
Conseguenza: qualsiasi rank22 ottenuto ricomprimendo **una sola sottosomma** della formula data richiede almeno **nove prodotti**. Nessuna conclusione per rank22 generale, border rank o trasformazioni che cambiano prima l'intera formula.
 
Riproduzione dei filtri: `fmm_Ballard_subset_matroid_defects.cpp` e seed C223; `fmm_Ballard_subset_koszul_fast.cpp` con argomenti `<seed C223> <corank C223> 8 8 2 <output C237>`. Audit finali 152, 27, 1: `fmm_Ballard_rankone_span_power_audit.py`, `fmm_Ballard_eight_uniform_audit.py`, `fmm_Ballard_eight_residual_15_audit.py`. I nove prodotti sono una scansione distinta C246.
