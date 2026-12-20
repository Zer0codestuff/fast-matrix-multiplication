# C549 · Un quadrato nel sistema dei minori: chiusi i decuple 203 e 294

**Rango ordinario 10 su C**, quindi su Q, per due nuove classi decuple della formula Ballard S2fix fissata. Sono ora **292/306** le classi residue chiuse, 14 aperte. Non è un lower bound per tutte le formule MM3.

Il raffinamento di C536/C543: quando la proiezione off-block dell'anchor rank-k ha piena dimensione m=d−1, un singolo quadrato nonzero `ℓ²` nella span dei minori rank-one vieta la base di m termini parzialmente rank-one. Esempi qui anche con rango dei minori esattamente sul limite numerico — il solo conteggio non basta. I rami dei pivot sono tutti coperti, inclusi i punti singolari della retta.

- **203**, modalità 0, normalizza `a₁−a₀=1`. Ricostruzione indipendente di tutti i minori 4×4 e copertura delle **7** componenti affini (5 rette e 2 punti); l'insieme dei complementi ha prodotto zero modulo l'ideale esatto. Nel replay: 15 witness determinanti, **8** witness di appartenenza di un quadrato.
- **294**, modalità 0, normalizza `a₂−a₁=1`. Tutti i minori 4×4 danno una unione di **3** rette, senza eccezioni: Groebner `a₀,a₂a₄,a₂a₆,a₃,(a₄−1)a₆,a₅+a₆`. Nel replay: 10 witness determinanti, **5** witness di quadrato.

`C542` organizza le prove (C534 i witness precedenti); `fmm_Ballard_ten_anchor_square_atlas_audit.py` rilegge direttamente le slice originarie e prova copertura dell'atlante via Gröbner esatto e complementi delle componenti. `fmm_Ballard_ten_anchor_square_witness_audit.py` ricostruisce indipendentemente i kernel da inversioni, verifica l'identità delle quadratiche con il quadrato, e rigioca tutti i fattori degli eccezionali. Risultati C544/C545.
