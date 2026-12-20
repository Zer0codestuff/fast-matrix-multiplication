# C579 · Collisione diagonale a 3-ciclo: rimane il solo punto z=−1 con un orientamento Fourier

Contesto residuo C578. Normalizza i due nodi tripli α₁=1, α₂=−1, `f₁=A+I`, `f₂=A−I`, `B=f₂⁻¹ f₁` con tre autovalori `b_p=γ ω^p`, p=0,1,2. Poni `d_p=1/b_p`, `z=γ⁻³=d_p³` (finito, z≠0,1). Gli autovalori di A sono `(b_p+1)/(b_p−1)`. Usa un qualunque J diagonale complementare a F e un funzionale w sul diagonale con w(J)=1 e w(F)=0.

## Il nodo del blocco diagonale residuo è sempre −1

La slice media su G a f_i ha rango2 (esattamente un nodo spento e due pesi nonzero, con base Lagrange invertibile). È `diag(f_i(a_p))−δ_i w⊗w`, quindi il lemma del determinante dà `δ_i=(∑ w_p²/f_i(a_p))⁻¹`. I pesi annihilatori sono `w_p∝1/P'_A(a_p)∝d_p(1−d_p)`, dalla derivata di `(x+1)^3−z⁻¹(x−1)^3`. Siccome `f₁(a_p)=2/(1−d_p)`, `f₂(a_p)=2d_p/(1−d_p)`, le due somme sono, a scala comune nonzero, `−9z`, `+9z`. Dunque entrambe δ nonzero e **δ₂/δ₁=−1**. Per C574 questo forza K,L⊂D0, e dalla coincidenza dei supporti delle due covarianti, entrambe le deviazioni centrate annullano J. Denota X il ciclo in ordine p→p+1, Y il ciclo reciproco; K ha una retta r∈X, una s∈Y; L ha `r′=Ad(f₁)r`, `s′=Ad(f₁)s`. (L'orientamento di ω può essere scelto nel senso dell'ordinamento dei b_p.)

Su D, le slice ordinarie si separano in uno scalare J, un blocco X×Y e un blocco Y×X, ciascuno, dopo i kernel, di dim2. La correzione centrata di ogni isolante è esattamente rank1 sui due blocchi e senza blocchi incrociati di stesso grado: la base Fourier su K assegna una coordinata a r e una a s, perché entrambe le vere quadratiche diagonali ivi sono zero. Le covarianti vere identificano i due covettori Fourier nei rispettivi duali dei cicli.

## Due spettri di ordine2 e loro intersezione

Poniamo `U_m=∑ r_p s_p f₁(a_p) d_p^m`, `T_m=∑ r_p s_p f₁(a_{p+1}) d_p^m`, sui tre posti orientati e reciproci. f₁/f₂ sono invertibili e le due correzioni hanno rank1 sui blocchi, quindi U₀,U₁,T₀,T₁ nonzero. L'identità dei pesi di f₁ sopra dà
`T_m−ω⁻¹T_{m+1}=U_m−U_{m+1}` e la ricorrenza `U_{m+3}=zU_m`, `T_{m+3}=zT_m`.
Poiché `β_{f_i}(r,s)/β_{f_i}(s,r)=ε_i∈{ω,ω²}`, abbiamo `U₀=ε₁T₀`, `U₁=ε₂ω⁻¹T₁`.

Normalizza il blocco X×Y di f₁. In una coordinata 3D con un kernel, le due matrici sono `I−v u^T/m₀` e `D−Dv u^T D/m₁`, con u=r, v=(f₁(a_p)s′_p), D=diag(d_p) e m_j=u^T D^j v=T_j. Sull'iperpiano u^⊥ il primo è identità e il secondo ha traccia −m₂/m₁, determinante `z m₀/m₁` (traccia dell'aggiunta del 3×3 con kernel). Dunque
`p_X(l)=l²+(T₂/T₁)l+z T₀/T₁`.
Dualmente il blocco Y×X usa diag(ω⁻¹d_p) e U_j, quindi
`p_Y(l)=l²+ω⁻¹(U₂/U₁)l+ω z U₀/U₁`.

Il calcolo esatto `fmm_p7_diagonal_cycle_spectral_audit.py` nella base 1,ω controlla le quattro scelte:

| ε₁,ε₂ | Intersezione degli spettri X e Y |
|---|---|
| ω,ω | nessuna (resultante `3 z²(z−1)`) |
| ω,ω² | `p_X=(l+ω)(l−z)`, `p_Y=(l+ω²)(l−z)` |
| ω²,ω | `p_X=p_Y=l²−z` |
| ω²,ω² | nessuna (resultante `−3 z(z−1)`) |

Le cinque ordinarie, dopo normalizzazione con la slice f₁ su supporti 5D, danno una base di coppie e quindi i loro nodi sono precisamente gli autovalori della pencil. Se X e Y non condividono nodo, nessuna coppia può avere contemporaneamente prima e seconda gamba nonzero su X (le due corrispondono ai blocchi opposti). Allora le ordinarie non contribuiscono su X³, e le due triple contribuiscono solo cubiche pure, non all'alternanza. Ma il vero ciclo su X ha alternanza nonzero. Quindi ε₁≠ε₂.

## Il nodo J deve incontrare un ciclo

Se il nodo −1 di J non appartiene a p_X o p_Y, l'unica coppia ordinaria con una gamba nonzero su J ha entrambe le gambe esclusivamente su J, dalla decomposizione simultanea. Prendi un r₀ in K⊂D0, y∈D0. Sulla fetta `tr(J r₀ y)`, tutte le ordinarie si annullano: perché r₀ è nel kernel sinistro, oppure J interroga una gamba della coppia esclusiva e l'altra interroga D0. Le eccezioni danno esattamente `∑µ_i(J)H_i(r₀,y)` (u_i(J)=v_i(J)=0). Dalle isolanti questo è `β_C(r₀,y)` con `C=∑ µ_i(J) f_i/λ_i(f_i)∈F`. Dunque `(J−C)r₀=0` per tutti r₀∈K. Una retta mista di un ciclo contiene almeno due archi con origini distinte, e per via delle **due** covariance (usa anche r′∈L e la colonna di J) si ottiene analogamente `r′(J−C)=0` per L. Poiché r′ e r hanno gli stessi supporti di arco, si forzano nulle tutte le **origini e arrivi** dei due archi, cioè tutti e tre i valori diagonali di J−C. Contraddice J∉F.

Dalla tabella, per ε₁≠ε₂ il nodo J appartiene a un ciclo **solo se** `(ε₁,ε₂)=(ω,ω²)` e `z=−1`; nell'altro caso servirebbe z=1 escluso. Da C570, z=−1 implica u=0, nodo cubo β=0 condiviso con l'unico autovalore reale, spettro di A `{0,i√3,−i√3}` e pesi `(Γ₁,Γ₂,Γ₃)=(−3,−3,9)` nella normalizzazione α₁=+1, α₂=−1.

**Conclusione:** nel diagonale p7 F2 nonalgebra tutto il residuo si restringe a questo singolo punto spettrale e orientamento Fourier; lì il nodo −1 ha molteplicità 3 (J e i due cicli), non ancora chiuso. Nessun lower bound globale su rank22.
