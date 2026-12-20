# C625 · Doppio P W4: tutti i misti cappio/scambiato invertibili esclusi

**Perimetro:** p7 F2 split h_out=0, doppio P grande e Q piccolo, W=4, φ e ψ invertibili, esattamente un kernel di tipo cappio. Con C613 copre ogni residuo invertibile in cui almeno un kernel è a cappi. Non tratta entrambi scambiati né mappe esterne singolari, né fornisce un lower bound globale per MM3.

## Normalizzazione e osservazione polinomiale

Sia K il cappio, L lo scambiato. L impone Γ₁=Γ₂=1 nella forma originaria C503. Le rotazioni Fourier indipendenti (u_i,v_i)→(ω^a u_i,ω^(−a)v_i) conservano H e la cubica e riducono a 1 entrambi i rapporti di K. Restano le tre fasi di L, parametrizzate da α=−ω^j, β=−ω^(−j) in `(u₂,v₂)=(αv₁,βu₁)`. Fase j=1 ha covarianze dipendenti, dunque non è ammessa. L'ordine inverso si trasporta con la trasposizione della moltiplicazione ciclica, che scambia K,L e sostituisce ω con ω²; il replay vale per entrambe le radici.

Scegli osservazioni X tali che le restrizioni C_i di K siano le due coordinate, e Y analoghe per L. Le matrici Fourier M_X,M_Y sono univoche: si ricavano dai due zeri covarianti rispettivi e dalle due C_i normalizzate. Sul lato X le tre sinistre P-only sono e₁,e₂,0 dopo scale. Sul Y le destre sono le tre direzioni (-1,t)/3, t³=1, in qualche permutazione, scalate da u,v,1 nonzero (la terza scala si sceglie perché la sua sinistra è lo star). Quindi J=β_P(X,Y)=M_XᵗHM_Y+[le prime due righe destre scalate], invertibile. Poniamo F=M_XᵗHL̂, E=K̂ᵗHM_Y, C=K̂ᵗHL̂; F ed E invertibili per disgiunzione covariante.

Per la retta comune r₀=R_K p=R_L q≠0, usa l'osservazione y=Y_L q≠0. Dalle covarianze e dal pairing Gram si ricavano, senza denominatori in u,v,
`q=F⁻¹Jy`, `p=G_K⁻¹(Cq−Ey)`, `x=F^(−T)(Cᵗp−G_Lq)`, e resta `Jᵗx=Eᵗp`.
Le concordanze a_i(r₀) per tutti e tre i prodotti P-only e g_i(r₀) per i due nonstar K aggiungono cinque equazioni lineari in y. A sinistra a|X e g|X sui due nonstar sono fissati da S_P(X,X) e dalla cubica pura, g|K dalla conica. A destra l'intero a|Y e g|Y si ricava esattamente dal sistema di 12 equazioni S_P(Y,Y), T*(l_i,y,y'), usando b|Y fissata e la conica per a|L,g|L. Il solve è invertibile in entrambe le fasi ammissibili. Poiché y≠0, la matrice 7×2 deve avere rango ≤1. C620 impone tutti i 21 minori e satura uv det J: **12 casi, 12 punti in Q(ω)**. C619 calcola equivalentemente con il determinante di J esplicitamente eliminato; C614 era uno scout con più componenti algebriche, non impiegato nella prova.

## Replay esatto per le fibre

C622 ricostruisce la geometria dei 12 punti senza scegliere l'orientamento di sl₂: la base orientata (r₁,r₂,[r₁,r₂]) ha Gram diag(1,1,−2); per G=K̂ᵗHL̂−EJ⁻¹F, la base L ha parte alta G_K⁻¹G e parte bassa determinata, a un segno, da Δ=G_L−GᵗG_K⁻¹G. Se Δ=0 i due piani coincidono, già escluso da C591. Negli altri casi si prende un pivot diagonale nonzero di Δ e si mantiene formalmente la radice λ con λ²=−Δ_jj/2. Si verificano il Gram, la matrice Fourier M e il solve S_P(V,D)=A(V)Bᵗ sulla vera V=R+X. Si confrontano i tre fattori B(R+Y) così forzati con le corrispondenti tre direzioni della conica duale su R+Y, secondo la permutazione vincolata dal blocco X×Y. Ogni direzione richiesta produce minori 2×2; l'ideale con le due relazioni λ²+Δ_jj/2 e ω²+ω+1 è [1] per **tutte le 12 fibre**. Entrambi gli orientamenti sono inclusi.

Replay: `fmm_p7_repeatP_W4_mixed_cross_observation.py` / C620 JSON; `fmm_p7_repeatP_W4_mixed_dual.py` / C622 JSON. Prossimo: entrambi scambiati C621/C624 e le carte singolari.
