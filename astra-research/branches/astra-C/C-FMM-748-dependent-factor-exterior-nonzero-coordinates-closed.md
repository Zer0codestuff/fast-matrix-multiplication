# C748 · Type II skew: fattori dipendenti esclusi quando tutte le coordinate dell'asse visibile sono nonzero

Contesto C733: F_raw=β w L a scala, con β,w indipendenti e β,L indipendenti. Suppongo L∈span(β,w). La retta esterna raw xvis coincide allora col radicale di Ω (annulla β,w), e il cubico F non dipende dalla coordinata Z lungo tale retta. Inoltre `H(xvis,xvis)=0`, perché G muore su X e β(X)=0. Qui assumo tutte le sei valutazioni raw sull'asse xvis **nonzero**. Le carte con coordinate nulle restano aperte.

Scrivi le forme raw `p_i(Z+L_i)`, `q_i(Z+M_i)` con L_i,M_i funzioni nelle due coordinate trasverse. Coefficiente Z³ del cubico: `Γ_f prod p + Γ_g prod q=0`. Coefficienti Z²,Z: i tre L_i e i tre M_i hanno stessa somma e stessa somma di prodotti a coppie. Dunque hanno media comune m e, nelle basi Fourier centrate con prodotti quadratici, `u v=U V`, dove L_i=m+u e₊+v e₋ e M_i=m+U e₊+V e₋. Se uv nonzero ma u,v dipendenti, anche U,V sono a scala della stessa forma e la differenza dei due prodotti dopo aver cancellato le medie è un cubo: contraddice F che ha almeno due fattori distinti β,w. Quindi per uv nonzero le due forme sono indipendenti e, tramite scambio di Fourier nella seconda tripla, `U=d u,V=d⁻¹ v`, d≠0. Tieni ε=±1 per l'orientamento relativo del secondo ciclo (lo scambio lo inverte).

Scrivi i coefficienti p_i in Fourier come `(p₀,P,Q)` e i q_i analogamente. Il bilancio pesato delle sei forme esaminato su Z,u,v dà per i secondi **`(−λp₀,−λ d P,−λ d⁻¹ Q)`**, λ=Γ_f/Γ_g. Il valore H(xvis,xvis) (somma di p_i p_{i+1} e q_i q_{i±1}) è quindi a scala nonzero `p₀²−PQ`; dunque p₀²=PQ. La condizione Ω(xvis,·)=0 valutata su u,v dà

```
(1+ελ d³) P² − (1+ελ) p₀ Q = 0,
(1+ελ d⁻³) Q² − (1+ελ) p₀ P = 0.
```

Per verificare le formule, il momento Fourier di H−Hᵗ da p è proporzionale a `P²−p₀Q` nel primo modo, perché `Σ_i p_i p_{i+1} ω^i = 3ω(P²−p₀Q)` e il cambio orientamento cambia segno allo skew. Per il secondo blocco inserire il coefficiente d del primo modo, e d⁻¹ del secondo, produce i cubi d³,d⁻³.

Se p₀≠0, normalizza p₀=1 e `r=P³≠0`. Le due equazioni danno `(1+ελ d³)r=1+ελ` e `1+ελ d⁻³=(1+ελ)r`, dunque `(1+ελ d³)(1+ελ d⁻³)=(1+ελ)²`. Questo forza d³=1, quindi **F=0**, assurdo. Non si divide per 1+ελ. Se p₀=0, rimane un solo tra P,Q nonzero. Per P nonzero, la normale skew impone `1+ελ d³=0`, mentre il coefficiente Z³ impone `1−λ² d³=0`. Allora λ=−ε, e poiché λ≠−1 si ottiene λ=1 e d³=1 (se Q è quello nonzero lo stesso per d⁻³). Uguale assurdo.

Infine se uv=0, anche UV=0, quindi ognuna delle due terne centrate possiede al più una coordinata Fourier. Se le due direzioni non sono indipendenti il cubico è un cubo o zero, vietato. Scegli i modi in modo che siano entrambi e₊, tenendo i segni ciclici separati. Le due forme centrate u,U ora indipendenti forzano nel bilancio pesato p_−=q_−=0; il valore H(xvis,xvis)=0 dà p₀=q₀=0 (perché q₀=−λp₀ e Γ_f+Γ_gλ²≠0). I vettori p,q sono quindi puri nonzero, e i due momenti skew in u,U proporzionali ai quadrati dei due coefficienti puri **non possono annullarsi** indipendentemente. Contraddizione.

Quindi nella carta Type II skew con fattori raw dipendenti è obbligatorio che **almeno una delle sei forme raw uccida anche l'asse visibile**. La classificazione delle coordinate nulle e dei fattori indipendenti resta da completare. Nessuna conclusione globale rank22.
