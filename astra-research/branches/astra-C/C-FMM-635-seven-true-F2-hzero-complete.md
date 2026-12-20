# C635 · Chiuso p7 F2 h_out=0, due eccezioni e un cubo, sopra C

Sette wedge veri e tutti attivi (sette orbite di tre), esattamente due orbite multi-traccia e un cubo, F dim2, tutte le uscite effettive centrali in F. **Il ramo è escluso su C.** Il risultato non è un bound globale rank22. Con C580 esclude anche il ramo separato F nonalgebra per questa firma. **Non** include F algebra con difetto h_out>0, m=6, altri numeri di eccezioni o wedge nulli.

## Ultimo sottoramo: doppio scambiato, W4, mappe invertibili

Gamma₁=Gamma₂=1. Normalizza il primo kernel scambiato per rotazioni Fourier; il secondo ha tre fasi di cui una esclusa dalla disgiunzione covariante. I due insiemi di tre nodi conici sono unità cubiche. Nelle basi X,Y delle due derivate cubiche canoniche le sinistre ordinarie su X sono le tre righe (-1,t)/3. Le destre su Y sono le stesse righe in una permutazione, con tre scale relative u,v,l≠0. Dunque il pairing fisico J=X×Y è determinato dalla permutazione e dalle tre scale, e deve essere invertibile.

- **C621**: usa le coordinate polinomiali della retta comune (C625), imponendo la concordanza di tutti i tre fattori per tutte e tre le P-only; 11 × 2, rango ≤1. Con C601, vincoli indipendenti di rango ≤2 dalle quattro proiezioni cubiche X²Y,XY² fuori dalle tre P-only, produce i 12 ideali esatti C624. I vincoli C601 sono ulteriori restrizioni necessarie, non un'affermazione di fattibilità delle loro fibre.
- **C628**: verifica la vera fattorizzazione S_P sul blocco R×R, valutando sugli insiemi delle quattro proiezioni dei kernel r₁,r₂,s₁,s₂. A e B assoluti seguono dalla conica C590 e dalle scale su X,Y già fissate. Per il normale n=[r₁,r₂], tr(n²)=−2 det G_K; Z_K(s_j)=−det G_K·λ_j e Z_L(r_i)=det G_K·det[s₁,s₂,r_i]. Usa a,b=det(J)·(λ₁,λ₂), e le tre equazioni Gram sui loro prodotti, senza scegliere segni. Il sistema esatto dà **6 basi unitarie** e **6 fibre** con a²=b²=ab=0, dunque piani interni coincidenti e scale ormai fissate in Q(ω).
- **C631**: in ognuna delle sei fibre coincidenti M annulla il normale raggio n. Il suo valore nella fattorizzazione deve essere quello del vero blocco S_P(n,n)=−2 det G_K, allorché le sole componenti di A(n),B(n) sono quelle Z (nessuna Q su R). Le equazioni normali e di concordanza sull'intero piano danno [1] per tutte le fibre; i residui scalari sono `−405/32,−9,−9,−9,−9,−324`. C632 riproduce l'esclusione anche dai momenti di traccia del blocco RXY quando si esegue su tutte le fibre.

## Copertura della firma indicata

C491 chiude il duale e i due nodi distinti con una tripla su ciascuno; C492 esclude i tre nodi distinti; C493 chiude entrambe le triple sul nodo piccolo Q. Per le due triple sul grande P, C503/C510 escludono W≤3, C613 e C625 escludono almeno un cappio invertibile, C630/C634 escludono tutte le estensioni singolari, questa nota esaurisce entrambe scambiate. Per altri casi della stessa firma senza questa condizione su F: C333 vale per F3 all-active, C335 senza cubo, C580 F2 nonalgebra. Restano **F2 algebra h_out>0** con nodo duplicato, o il profilo m=6 e2 c1, oltre a e≥3 e altri profili.

Artefatti C601/C621/C624/C628/C631/C632 e script `fmm_p7_repeatP_W4_swapped_{cross_observation,combine,pair_identity,same_plane,trace_all}.py`. Nessun upload.
