# C-FMM-221 · Tutti gli scambi uno-per-lato e 75.619 sottoinsiemi nonvuoti di Ballard sono minimi
 
Sia la formula 23 di Ballard S2fix partizionata nei blocchi T₁ (11 prodotti) e T₂ (12 prodotti). C196/C202/C205/C215 provano che, per **ogni** singolo prodotto s dell'altro blocco, T₁+s ha rango esatto 12 e T₂+s ha rango esatto 13. Le scansioni modulari di C196 danno minori nonzero di matrici intere, quindi lower bound in caratteristica zero; gli altri certificati sono uniformi di rango ordinario.
 
Il principio è solo subadditività: se la somma di n prodotti semplici ha rango n, ogni sottosomma su k prodotti ha rango k. Altrimenti la ricompressione di quella sottosomma, affiancata agli altri n−k prodotti, contraddirebbe la minimalità del totale n.
 
Dunque ciascun sottoinsieme contenente **≤1 prodotto da almeno uno dei due blocchi** ha rango esattamente il proprio numero di prodotti, poiché è sottoinsieme di una delle due formule aumentate minime. Questo comprende 12·2¹²+13·2¹¹−12·13=75.620 sottoinsiemi, 75.619 nonvuoti. Include due conseguenze:
 
1. **Tutti i 44 scambi uno-per-lato modulo rotazione sono esclusi** come strada per ricomprimere separatamente i due nuovi blocchi a costo ≤22. I nuovi blocchi sono sottoformule minime di T₁+y e T₂+x. C216 ne escludeva 20 tramite solo Koszul; la conclusione ereditaria non richiede altri calcoli.
2. **Nessun sottoinsieme di uno, due o tre prodotti può essere ricompresso**, e un sottoinsieme di quattro deve distribuire 2+2 per essere candidato. Più in generale, qualsiasi ricompressione locale che faccia scendere 23→22 deve coinvolgere almeno due prodotti da ciascuno dei due blocchi originali.
 
Vale in caratteristica zero e per decomposizioni effettive; niente conclusione per rank22 globale né per perturbazioni simultanee non descrivibili come ricompressione di una sottosomma.
