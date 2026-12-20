# C604 · Due cappi W4: retta comune, tre profili con un arco, chiusura 00 con due archi

**Perimetro:** residuo split p7 F2 h_out=0, doppio P grande e Q piccolo, W=4, mappe esterne entrambe invertibili e due kernel tipo cappi. C591/C599 escludono B diagonale e allineamento completo dei piani interni. Scriviamo B⁻¹=((h₁,n),(m,h₂)), con h diagonale noto; se l'unico offdiag è m, ribattezzare simultaneamente i moduli scambia n,m e le due fasi. I bit i,j denotano ζ=1,ω nei rispettivi moduli.

## Riduzione alla retta comune

Siano R_K,R_L le basi delle proiezioni interne nelle coordinate cappi, G_K,G_L i rispettivi Gram (entrambi invertibili), G=diag(H(K_i,L_i))−B il Gram incrociato. Dato r₀≠0 comune, scegli p,q nonzero con r₀=R_K p=R_L q. In particolare p=G_K⁻¹Gq e Gᵗp=G_Lq. Con ℓ=pᵗB e r=Bq, il vero sollevamento da K è r₀+X_ℓ, da L r₀+Y_r; a ogni forma a sinistra P-only il primo sollevamento dà zero, a ogni forma b destra dà zero il secondo.

Orienta l'arco i→j per a_i(X)=ξ_i e b_i(Y)=N_ij η_j, dove le coordinate ξ,η sono quelle d'osservazione della C591. Normalizza g_i(P)=1. Per S_P su X×X,Y×Y, e la restrizione pura a X³,Y³, si ricavano
a_i(Y)=−B_j η_j/N_ij, b_i(X)=−A_i ξ_i, g_i(X)=u_i ξ_i, g_i(Y)=v_j η_j,
con A_i=H(pF_i,pF_i), B_j=H(qF_j,qF_j), u_i=ΣpF_i³/(3A_i), v_j=ΣqF_j³/(3B_j). Qui pF,qF sono i vettori Fourier unitari C591, non i coefficienti p,q della retta. I due puri centrati e i fattori degli altri moduli non contaminano la coordinata perché la restrizione nonstar è monomodulo (C590) e Q ha sinistra nulla su X/destra nulla su Y. Su K, lo stesso fattore ha b_i(k_i)=x_i=c_iΣpF_i, g_i(k_i)=−1/c_i, c_i=γ_i(ω−ω²), e le valutazioni sull'altro vettore base sono nulle; sul lato duale a_i(l_j)=y_j=c'_jΣ qF_j pesata per ζ_j², g_i(l_j)=−1/c'_j. Questi segni si ottengono da S_P(x,k_i) e T*(k_i,k_i,x)=−C_i(x). C602 calcola direttamente i pesi via matrici 2×2.

Il medesimo a_i(r₀), b_i(r₀), g_i(r₀) deve arrivare dai due sollevamenti:
`−ℓ_i=(y_j q_j+B_j r_j)/N_ij;`
`x_i p_i+A_i ℓ_i=−N_ij r_j;`
`−p_i/c_i−u_i ℓ_i=−q_j/c'_j−v_j r_j.`
Per un solo arco i→j ciascuno degli altri prodotti è uno star da un lato e un nonstar dall'altro; le due uguaglianze aggiuntive sono x_j p_j+A_jℓ_j=0 e y_i q_i+B_i r_i=0. L'equazione Gram e tutte le concordanze sono un sistema a due colonne in q con kernel nonbanale. C602 impone direttamente i 2-minori e satura g n det(B⁻¹), anche m per due archi. Il calcolo è omogeneo: se tutti γ sono moltiplicati per c, B,G_K,G_L,G cambiano di c, n,m,h,A,B_j di c⁻¹, x_i,y_j restano uguali, c_i,c'_j di c e u_i,v_j di c⁻². Quindi γ₂=1 nel calcolo non perde alcuna fase candidata.

Per due archi, C600 aggiunge i 2-minori ottenuti eliminando le prime due coordinate dalla span ≤3 di star+due Q in Y×X. Infatti le quattro matrici residue X²Y,XY², S_P|Y×X e S_Q|Y×X devono stare nello span delle tre dyadi: la star è invisibile su a|X e b|Y, perciò lascia solo un suo prodotto di Y×X per ordine; per le Q vale lo stesso. Due dei quattro vettori misti hanno diagonali D₁,D₂ nonzero su posti distinti; eliminandoli restano le quattro righe per due colonne scritte nello script C600.

## Esito esatto

- Un arco: per 01,10,11 la base di Gröbner razionale C602 è [1]. Per 00 è necessaria g n²=1/9. Tale curva non è qui chiusa.
- Due archi, 00: i vincoli C600+C602 riducono a g³=1, m²+gm/3+5g²/18=0, n=−g/3−m. Sono sei candidati; il seguente test li esclude tutti.
- Due archi, 01,10,11: le basi attuali non sono unità; nessuna affermazione di chiusura.

In 00 a due archi considera T(r₀,x,y)=ξᵗWη. Il vero blocco è y r₀ x, perciò WB è simile a r₀ᵗ (dato B=φᵗψ), in particolare ha traccia **zero**. Le Q non contribuiscono in questo ordine: le loro sinistre appartengono a Y*, le destre a X*, ed r₀ è in R. La star è comune, con a|X=b|Y=0 e a(r₀)=b(r₀)=0 per i due sollevamenti, quindi non contribuisce neppure essa. La diagonale di W viene dai centrati, `Σ_z M(r₀)_z pF_i[z]qF_i[z]` nel modulo i, con `M(r₀)=K̂ p−Σ_i pF_iℓ_i`. Ogni arco i→j contribuisce soltanto `N_ij g_i(r₀)−u_i B_j b_i(r₀)/N_ij−v_j A_i a_i(r₀)` nel suo posto. Ricostruendo W esattamente su Q(ω,i), ciascun candidato dà traccia fra `−√3+i√3` e `√3+i√3`, mai zero. La traccia riscalata è c⁻¹ volte l'altra, dunque la condizione è indipendente dalla scelta di γ₂. Il quadrato fornisce anche errore ±16i/3, non necessario.

Replay: `fmm_p7_repeatP_W4_loop_antidiagonal_rank.py`, `fmm_p7_repeatP_W4_loop_cross_compat.py` e `fmm_p7_repeatP_W4_loop_trace00.py`; copie esatte C600/C602/C603 JSON. Nessun risultato globale MM3/rank22.
