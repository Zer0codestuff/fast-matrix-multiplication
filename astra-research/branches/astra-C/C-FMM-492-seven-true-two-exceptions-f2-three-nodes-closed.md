# C492 · p7 F2 h_out=0, tre nodi distinti: esclusione esatta

Contesto C491: F split dim2 con idempotenti P rank2,Q rank1, due triple e un cubo, h_out=0 e tre nodi centrali distinti. Tutti sono nonassi (C491), quindi rappresenta i nodi come `λ_i(pP+qQ)=ℓ_i p+q`, con ℓ_i distinti nonzero, i=1,2 triple e i=3 cubo. Pesi cubici centrali Γ_i nonzero:
`∑Γ_i(ℓ_i p+q)^3=2p³+q³`.
Pertanto ∑Γ_i=1, ∑Γ_i ℓ_i=∑Γ_i ℓ_i²=0, ∑Γ_i ℓ_i³=2. Dalla ricorrenza del polinomio dei tre nodi `ℓ₁ℓ₂ℓ₃=2`, e Γ_i sono i pesi di valutazione a zero di Lagrange. Indica con H_i gli aggiornamenti centrati, normalizzati a λ_i (γ_i=Γ_i/3 per singolo termine ciclico). In coordinate Fourier delle deviazioni u_i,v_i, H_i è `Γ_i(ω u_i⊗v_i+ω² v_i⊗u_i)` fino allo scambio dei due ω; sulla cubica D³ il contributo è Γ_i(u_i³+v_i³). Cubo e medie su D zero.

## Due ancore di saturazione e invarianti dei kernel

D=R+X+Y in C335 (R=sl₂, X=PMQ,Y=QMP, dim 3+2+2). Prendi f_i=P−ℓ_j Q, con j l'altra tripla: annulla λ_j ma λ_i(f_i)=ℓ_i−ℓ_j≠0. β_{f_i} è invertibile rank7 su D, e S_{f_i}=β_{f_i}−λ_i(f_i)H_i, cinque ordinarie rank≤5 più un centrato rank2: è saturato. Le ordinarie sono indipendenti, e i kernel K,L hanno dim2. Poiché f_i è invertibile e H_i ha supporto comune U_i, le mappe di β_f sui due kernel danno `f_i K = L f_i` usando il pairing traccia (f_i preserva D da entrambi i lati). Dunque L=f_i K f_i^{-1} per i=1,2. K è invariante per la composizione delle due coniugazioni, che ha autovalori 1,t,t^{-1} su R,X,Y, t≠1 dalle direzioni distinte.

K∩R=0: se r∈K∩R, allora r∈L, e β_f(r,·)=β_f(·,r) perché f commuta con R. Lo skew di H_i annulla r, ma sul piano centrato è nondegenere, quindi d_i(r)=0 e β_f(r,·)=0, impossibile. Pertanto K⊂X+Y (la parte R si separa sempre per invarianza). Se t≠−1, K si scinde in X,Y; se t=−1, può essere un piano misto.

## t≠−1: rette pure su X,Y e pesi incompatibili

K non può essere tutto X o tutto Y: dalla immagine β_f(K,·), U_i sarebbe il supporto opposto, che annulla tutti i vettori di K, assurdo. Quindi K è somma di una retta X e una Y, e L=K. Per r,s nonzero su queste rispettive rette, β_{f_i}(r,·),β_{f_i}(·,r) sono nonzero e proporzionali; nella forma Fourier di H_i questo impone che esattamente una tra u_i(r),v_i(r) sia nonzero, e che il rapporto dei coefficienti P/Q di f_i sia ω o ω². Per s accade l'altro modo Fourier: il rapporto nella coppia di valutazioni si inverte perché s è in Y. Quindi i due rapporti distinti degli f_i danno `{ℓ₁,ℓ₂}={−ω,−ω²}`. Inoltre β_{f_i}(r,s)≠0: su K l'accoppiamento di H_i ha rank2, perché d_i|K iniettivo (H_i(K,·)=β_f(K,·) rank2), e i due vettori sono direzioni Fourier opposte.

Sulle cubiche in r e in s le ordinarie muoiono, e la vera traccia è zero (vettori puri X/Y). Moltiplicando le due cancellazioni dei cubi Fourier si ottiene `H₁(r,s)^3/Γ₁ = H₂(r,s)^3/Γ₂` (i coefficienti ω hanno cubo 1). Ma `H_i(r,s)=tr(rs)/(ℓ_i−ℓ_j)`, con tr(rs)≠0, quindi Γ₁=−Γ₂. In realtà ℓ₁+ℓ₂=1 e ℓ₁ℓ₂=1, dunque ℓ₃=2 e Γ₃=ℓ₁ℓ₂/[(2−ℓ₁)(2−ℓ₂)]=1/3, perciò Γ₁+Γ₂=2/3. Contraddizione.

## t=−1: rapporto skew/sim e pesi incompatibili

Scrivi ℓ₁=a, ℓ₂=−a, e T(r,s)=tr(r_X s_Y) su K. La β_{f₁} compressa su K è T+a Tᵀ, quella di f₂ è T−a Tᵀ. Per entrambe le H_i, d_i|K è invertibile come prima e il rapporto `det(skew)/det(sym)=3` è invariante per congruenza e scala. Entrambe le parti di T sono quindi nondegeneri, a≠±1, e dalle due equazioni segue `((1−a)/(1+a))⁴=1`. Essendo a≠0, i soli valori sono a=±i. Ne segue ℓ₃=−2/a²=2.

D'altra parte su **tutto K** la cubica vera è zero, perché K⊂X+Y (cammini alternati di lunghezza dispari). Le due coppie di forme Fourier su K sono basi; quattro potenze cubiche binarie di direzioni distinte sono indipendenti, e ogni forma va cancellata dalla corrispondente dell'altra tripla. Le due scale α,β soddisfano α³=β³=−Γ₁/Γ₂, anche se le basi sono scambiate. Perciò il rapporto fra le quadratiche di H₂ e H₁ su K ha cubo Γ₂/Γ₁. Quello vero è `−(1−a)/(1+a)` (divisori λ₁(f₁)=2a, λ₂(f₂)=−2a). Dai pesi cubici Lagrange con ℓ₃=2 si ha invece `Γ₂/Γ₁=−(a−2)/(a+2)`. Le due condizioni chiedono `((1−a)/(1+a))³=(a−2)/(a+2)`, falsa per entrambi a=±i (per i il membro sinistro è i, e i(i+2)≠i−2; l'altro è complesso coniugato). Contraddizione.

Quindi nel profilo p7 F2 h_out=0 e2 con un cubo resta soltanto il nodo doppio contenente entrambe le triple. Le classi h_out>0, m=6, altri e non sono coperte.
