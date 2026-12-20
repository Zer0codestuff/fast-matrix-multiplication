# C667 · Ballard decuples 292 e 295 esclusi a rank9 sopra C

**303/306** classi residue certificate. Le tre non chiuse sono `0,115,119`. Non è un lower bound globale per MM3, né una formula rank22. Si usa il nuovo scambio di basi di C655 su due slice rank1 effettive e indipendenti (verificate sulle tensoriali raw), che lascerebbe core shiftato **4×7×6 rank≤7**, ora con una sola modalità potenzialmente saturata. C660 ricostruisce le matrici e i fattori degli shift; C666 rigioca le identità e, per la carta nonconcisa, un minore Koszul 22×22.

Se il lato 7D è conciso, una formula a rank≤7 implica che l'immagine delle sette coordinate k di quel lato (matrici di 4×6) sia generata da punti rank1. Per ogni k, le sei colonne `C₀,..,C₅` di seguito sono le sei forme lineari in x₀..x₃ risultanti. Rank1 richiede che tutte siano proporzionali.

## 292
La sinistra è concisa 7D per qualsiasi shift (il quoziente C660 annulla gli shift ma mantiene rango7). Poniamo p=k₀+k₃+k₆. Le forme indipendenti dagli shift sono
`C₅=p x₀`, `C₄=−(k₃+k₆)x₀+k₃x₁+k₆x₂`,
`C₀+C₁=k₀x₀+k₁x₁+k₄x₂+(k₁−k₃)x₃`,
`C₂+C₃=k₀x₀+k₂x₁+k₅x₂+(k₂−k₃)x₃`.
Se p≠0, la proporzionalità con x₀ forza k₃=k₆=k₁=k₄=k₂=k₅=0. L'unico punto così possibile è e₀ e, perché esista, lo shift a₀ dev'essere multiplo di x₀ (guarda le colonne 0,1). Se a₀ non lo è, tutti i punti rank1 stanno nell'iperpiano p=0, impossibile. Se a₀ è multiplo di x₀ allora:
- per p=0 e C₄≠0, confrontando i coefficienti x₃ nelle due somme si ottiene k₁=k₃;
- per p=0 e C₄=0, si ha k₃=k₆=k₀=0. Le colonne 0,1 hanno coefficienti k₁ rispettivamente in x₁ e x₃ e non nella posizione scambiata, quindi k₁=0 se devono essere proporzionali.
Anche il punto e₀ soddisfa k₁=k₃, dunque il luogo rank1 non genera tutta la sinistra. Contraddizione.

## 295
La sinistra 7D può perdere concisione soltanto nella carta **a₀=a₁=−x₀**: il quoziente senza shift in C660 mostra che l'unica relazione candidata è la riga 0 (indici 0), e il suo annullarsi impone queste due uguaglianze. In tutte le altre carte è concisa. Dalle matrici raw
`C₂−C₄=(k₆−k₅)(x₁−x₂)`,
`C₃−C₅=(k₂+k₅−k₃−k₆)x₁+(k₂−k₃)x₃`.
Se k₆≠k₅, rank1 forza tutte le forme proporzionali a x₁−x₂: la seconda differenza impone k₂=k₃ e poi k₅=k₆ perché manca il coefficiente x₂. Contraddizione. Il luogo rank1 vive quindi in k₅=k₆ e non può generare tutta la sinistra.

Nella carta eccezionale fissa si elimina la riga 0 nulla. La Koszul p=1 del core 4×6×6 ha rango esatto 22 e ogni termine rank1 contribuisce al più 3: una formula di rango7 darebbe ≤21. C666 costruisce la matrice con i segni dell'algebra esterna e riproduce un minore 22×22 nonzero.

Entrambi i decuple hanno dunque esattamente rango10 (upper bound dai prodotti originali).
