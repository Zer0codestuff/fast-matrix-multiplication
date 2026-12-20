# C627 · Il decuple Ballard 276 ha rango ordinario 10 su C

**298/306** classi residue certificate. Le otto non chiuse sono `0,115,118,119,239,258,292,295`. Non è un lower bound globale per MM3, né una formula rank22.

Nel modo 2 la dimensione delle slice è 7. Un'ipotetica formula con 9 prodotti dà una base duale in cui ciascuna slice usa al più k=9−7+1=3 prodotti. Almeno una è fuori dall'iperpiano a₁−a₀=0 e si normalizza a₁−a₀=1. C612 ricostruisce le 10 componenti lineari (sette rette, due punti, un piano) dei candidati rank≤3; C616 ricostruisce **tutti** i minori 4×4 della vera matrice di slice e prova la copertura con 79 stati, nessun residuo finale. I dati fittizi del chart servono soltanto a proporre l'iperpiano, mai come ipotesi o prova.

Ogni anchor candidato ha una esclusione verificata (C626 in ricostruzione indipendente):
- 22 certificati di rango dei minori quadratici delle due proiezioni e 9 quadrati nonzero che appartengono alla span dei minori; tutti i fattori degli eccezionali sono ripercorsi.
- In tre foglie, due anchor distinti `(0,1,0,−1,0,0,0)` e `(0,1,0,−1,−1,0,0)`, il test quadratico non basta. C618 normalizza con i veri nuclei sinistro e destro; l'anchor ha rango 3 e l'osservazione delle sei slice complementari è iniettiva. Tutti i punti parziali rank-one soddisfano `q₀+q₁+q₄=0`, provato con base di Gröbner [1] dopo introdurre `1-f(q₀+q₁+q₄)` e tutti i minori 2×2 delle due proiezioni. Quindi questi punti non possono generare l'intera immagine di dimensione 6, come dovrebbero i sei prodotti residui.
- C615 dà una ricostruzione distinta dei due luoghi parziali; non prova l'esclusione da soli campioni, e non è usato al posto della saturazione esatta.

Replays: C612 JSON + `fmm_Ballard_ten_anchor_square_atlas_audit.py` (C616); `fmm_Ballard_ten_anchor_square_fastpivot.py` (C623); `fmm_Ballard_ten_case276_partial_span_audit.py` (C618); `fmm_Ballard_ten_case276_combined_audit.py` (C626). Il nuovo recupero pivot è su campioni solo per suggerire i pivot; i determinanti, le relazioni e il kernel vengono verificati esattamente.
