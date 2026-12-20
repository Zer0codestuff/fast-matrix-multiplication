# C797 · Tripla raw3 Q interna: un centro invisibile con Q completamente assente

Profilo residuo C766, con R0=ker n, dim2, n la covariante interna raw Q. Le cinque ordinarie sono P-attive, esattamente tre Q-active e due P-only. Queste ultime uccidono entrambe le rette h=x₀,k=y₀ su a,b, e su R0 sono basi indipendenti. Dunque
`L_P=ker b_{P-only}={z:S_P(R0,z)=0}`, `K_P=ker a_{P-only}={z:S_P(z,R0)=0}`.
Le due centrali g delle P-only su span(P,R0) (dim3) hanno un centro comune annullato **nonzero** t=A P+r₀, con r₀∈R0. Le Q-actives vedono zero su t con a e b, e il raw Q è interamente spento su t. Quindi su L_P×K_P la slice t, sottratto il solo raw P, si annulla sui margini che annullano A_Q a sinistra o B_Q a destra. Sul primo margine è lecito usare k (che sta in L_P e annulla tutte a), sul secondo h (che sta in K_P e annulla tutte b). Poiché raw P è cieco a h,k, segue
`k (A I+r₀) (K_P)_X=0,quad (L_P)_Y (A I+r₀) h=0`.

La proiezione (K_P)_X può essere propria soltanto se S_P(·,R0) contiene una covariante pura X. La sola possibile è x* (annulla h). Risolvendo S_P(·,r)∈C x* per r∈R0 e usando F=x*+u,G=y*+w del singleton, si vede che r è multiplo nonzero di r_u e `r_u∈R0, (H_P^{-1})_{11}=⟨u,u⟩,(H_P^{-1})_{21}=⟨w,u⟩`. È anche sufficiente. Duale: (L_P)_Y propria solo se `r_w∈R0, (H_P^{-1})_{22}=⟨w,w⟩,(H_P^{-1})_{21}=⟨w,u⟩`. Quando entrambe proiettano in pieno, t deve avere blocco fisico 2×2 rank1 con kernel destro h/sinistro k: t∝E₂₂ nel caso accoppiato; t∝E₁₂ nel caso incrociato (h=e₁,k=e₂*). Le due proiezioni proprie e i due tipi di centro richiedono ancora i restanti margini.

Questo è un nuovo vincolo necessario, non chiusura del residuo tripla.
