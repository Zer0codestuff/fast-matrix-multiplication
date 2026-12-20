# C641 · Due triple su P con difetto: classificazione delle rette centrali

Contesto C636: sette orbite vere e attive, F2 split h_out=1, due triple sul P rank2, cubo sul Q. K,L sono piani, e le sei restrizioni raw iniettano ciascuno nel supporto centrale. Pesiamo la prima tripla Γ₁, la seconda Γ₂, sia λ=Γ₁/Γ₂ nonzero e ≠−1. Lo spazio ambientale di cinque coordinate è l'iperpiano `λ Σf_i+Σg_i=0`, la cubica di condizione `λ f₁f₂f₃+g₁g₂g₃=0`. La forma alternante del correttivo centrale deve annullarsi su K e su L. Le due classi seguenti sono esaustive per le rette proiettive necessarie, non sono condizioni sufficienti per la formula.

## Due prodotti nulli
Una coordinata f_i e una g_j spariscono identicamente. Per ognuna delle nove coppie i,j, rimane l'iperpiano 3D delle quattro coordinate superstiti. La forma skew sulle quattro è somma di due blocchi simplettici nondegeneri, con pesi λ,1; sull'iperpiano ha radicale 1D. Ogni K/L 2D isotropo deve contenere il radicale, quindi è scelto da una sola famiglia proiettiva di rette. Se le coordinate rimaste sono in ordine di arco, la direzione radicale ha coordinate proporzionali a `(ε_f,−ε_f,ε_g,−ε_g)` con ε_f,ε_g∈{−1,1} secondo la parità del paio. La sua norma nel bilineare centrale è −(Γ₁+Γ₂)/3=−2/3, mai zero. Il caso con più zeri è incluso scegliendo una delle coppie.

## Due prodotti nonnulli
Per fattorizzazione, esiste una permutazione π e moltiplicatori d_i nonzero (indicizzati dopo avere allineato i fattori con f_i), con `g_{π⁻¹(i)}=d_i f_i` e `d₁d₂d₃=−λ`. Sia p=sgn(π). Se non tutti d_i=−λ, la proiezione f(K) è esattamente il piano `Σ(λ+d_i)f_i=0`. In 3D la forma skew nel grafico ha vettore duale `(λ+p d₂d₃,λ+p d₁d₃,λ+p d₁d₂)` (si è diviso per Γ₂). Il suo annullarsi sul piano equivale quindi a
`σ₁+pσ₂=3(p−λ)`, `σ₃=−λ`.
Equivalentemente, per p=+1 si ha `Π(1+d_i)=4(1−λ)`, per p=−1 `Π(1−d_i)=4(1+λ)`. Questo è un vincolo di grado basso a una curva per ogni λ, invece di una Grassmanniana di piani.

La carta eccezionale d_i=−λ tutti obbliga λ=1 (l'altro segno è vietato). Se p=+1 la forma skew è nonzero ma basta un piano isotropo contenente la sua retta radicale. Se p=−1 la forma skew si annulla su tutto il f-spazio e qualunque piano passa questo test (non è una formula, perché restano i vincoli fisici e K dim2). C636 aveva solo escluso Kdim3 in tale carta. Analogamente a sinistra/destra.

## Prossimo attacco
Per ciascuna coppia di rette centrali si può riusare la strategia C590 senza assumere due sole rette Fermat: le quattro fette ordinate del residuo T*(K²,V) danno un sottospazio di matrici 2×2, e ogni riga corrispondente a una delle 3 P-only è una rank-one b(K)⊗g(K). Se il sottospazio ha dim3, il determinante dà una conica; la parte con I/S_P fissa b(K) linearmente nelle stesse coordinate, dunque resta il confronto proiettivo di due coniche/cubiche. Le carte con concisione inferiore richiedono un criterio distinto. Nessuna chiusura del ramo W5, nessuna formula rank22.
