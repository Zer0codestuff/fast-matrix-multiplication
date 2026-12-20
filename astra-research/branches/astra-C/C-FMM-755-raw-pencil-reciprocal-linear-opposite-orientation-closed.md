# C755 · Carta generica opposta chiusa completamente via pesi reciproci

Contesto C734/C739, con nonzero coefficienti raw sulle tre coordinate, `a=(1,p,q), b=(1,p/q,p)` e `p q (p−1)(p−q)(q−1)≠0`. Risolvo la **carta ad orientamenti opposti**, senza presupporre l'unicità della famiglia razionale C739, senza escludere determinanti delle terne nulli. Il metodo usa soltanto momenti lineari e mostra immediatamente la violazione fisica.

Scrivi le forme fisiche dei due blocchi come s_i F_i e t_i G_i, con F_i,G_i le due terne normalizzate. Coefficiente X³ dà `P=Γ_f ∏s_i=−Γ_g ∏t_i≠0`. Allora ciascun prodotto pesato a due fattori è P volte l'inverso del terzo coefficiente; introduci le sei incognite reciproche `x_i=1/s_i`, `y_i=1/t_i`. Normalizza `H=(P/3) h`, `F_raw=P K₀ XYZ`, `τ=(P/3) τ₀`; entries h sono **lineari** nelle sei incognite, e K₀,τ₀ dipendono solo dalle due forme normalizzate. Con orientamento relativo ε si ha

```
h_{jk}=Σ_i [x_{i+2} F_{ij}F_{i+1,k}−y_{i−ε}G_{ij}G_{i+ε,k}],
K₀=(p−1)(p−q)(q−1)/q, τ₀=det F−ε det G.
```

I cinque vincoli necessari sono `h_YY=h_YZ=h_ZY=0`, `h_XZ−h_ZX=0`, e `(h_XY−h_YX)τ₀−K₀(h_XY+h_YX)=0` (radicale fisico di C739). Sono un sistema lineare omogeneo 5×6. `fmm_double_triplet_pencil_reciprocal_linear.py` espande esattamente i sei massimi minori con segni. Per **ε=−1** essi sono proporzionali a

```
(q,p,pq ; p,pq,q),
```

con fattore comune nonzero `2p(p−1)³(p−q)³(q−1)³/q³` (il vettore può essere riscalato a segno). Tutte le quantità di quel fattore sono nonzero per la stessa F nonzero, senza restrizioni sulle det F o G. Dunque il kernel è precisamente quella retta. Su di essa **h_ZZ=0**, e anche `∏x=∏y` (quest'ultimo da solo violerebbe Γ_f+Γ_g=2, perché Γ_f=P∏x, Γ_g=−P∏y). Per il Gram fisico C739 richiede h_ZZ≠0 con dK nonzero. Contraddizione.

È un'esclusione dell'intera carta C734 **opposta**, non solo una curva interpolata. Per ε=+1 la condizione conica C735 rende il sistema di rango inferiore; la sto trattando separatamente. Nelle carte con coefficienti normalizzati X/Z nulli, il confronto degli ordini in Y porta a una normal form con due fattori puramente Y (uno per tripla), da certificare separatamente. Nessuna conclusione per rank22 globale.
