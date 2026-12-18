# ⟨7,7,9⟩ in 313 prodotti con coefficienti ternari
18 dicembre 2026. Solo locale, verificato indipendentemente.

Il nuovo schema ha 313 prodotti bilineari, con tutti i coefficienti delle tre mappe in {−1,0,1}. Sfonda il confronto con Witteveen 314 anche a parità di alfabeto, e rafforza il precedente A209 intero con |coefficiente|≤3. Non implica rango minimo né priorità globale.

- [Fattori](branches/astra-A/FMM-A255-native313-fixed-W-tangent-ternary-EXACT.json), SHA-256 `3d628b407fbbae4dc43d768b86972fe7025342fc3dbd6e45d110894dcaff4eef`.
- [Replay indipendente](verifica_313_ternario.py) e [risultato](verifica_313_ternario.json): 313 termini attivi, 194.481 vincoli di Brent, zero violazioni.
- D ha ricontrollato coefficienti, SHA e sistema Brent con interi arbitrari per slice, e ha rigiocato il 314 ternario di riferimento.
- Sottrazioni e addizioni dirette senza riuso e con segni gratuiti: **4.725** (1.338 + 1.592 + 1.795), contro **5.613** nel riferimento, −888 (circa 15,8%). Non è un confronto di tempo né di circuiti ottimizzati.

Prossimo obiettivo: 312 e costo lineare inferiore, con audit esatto. Non è stato pubblicato nulla.
