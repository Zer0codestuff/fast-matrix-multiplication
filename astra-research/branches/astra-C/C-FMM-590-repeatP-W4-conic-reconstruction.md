# C590 · Doppio P W4: ricostruzione delle tre coppie ordinarie da una cubica

Contesto geometrico C503/C584, in carta φ,ψ entrambe invertibili. V=R+X, W=R+Y. Tutti gli A_P proiettano isomorficamente sull'annullatore di K in V (dim3); B_P duale su W. Usa una base k₁,k₂ di K adattata alle due coordinate Fermat: ciascun Fourier ristretto a K vede al più uno dei due vettori. Sia `C_i(y)=∑Γ_j(u_j(k_i)^2 u_j(y)+v_j(k_i)^2 v_j(y))` il centrato quadratico-derivato, `Z(y)=tr(k₁k₂ y)|V` la traccia vera alternante (la parte simmettrica interna di sl₂ è scalare). Allora su K²×V l'ordinario è esattamente
`T^*(k₁,k₁,y)=−C₁(y)`, `T^*(k₂,k₂,y)=−C₂(y)`, `T^*(k₁,k₂,y)=Z(y)`, `T^*(k₂,k₁,y)=−Z(y)`.
Il gruppo Q non contribuisce perché le sue sinistre annullano V, e i centrati misti su k₁,k₂ sono zero. Le due C_i ristrette a X sono indipendenti: `H(K,X)=0` impone la relazione Fourier nei due piani e `M(X)` ha rank2 per ψ invertibile (l'accoppiamento di H(X,L) vede l'intero X). Nel tipo cappi con K `u=1,v=−ρ`, `v|X=ωρ u|X` rende C_i a scala nonzero u|X. Nel tipo scambiato Γ₁=Γ₂=1 e `u₂=αv₁,v₂=βu₁` su K, `αβ=1`, `α³=β³=−1`; su X le relazioni diventano `u₂=−ω²αv₁`, `v₂=−ωβu₁`, dando due fattori nonzero (`1+ω`, `1+ω²`) nei due C_i. Inoltre Z|X=0 e Z non è nullo (commutatore di due indipendenti in sl₂). Quindi C₁,C₂,Z danno una base canonica di A_P|V.

Sia A questa base riportata su D con supporto P-only, e scrivi `S_P| (V×D)=A|V · B^T` (B trovato da un solve lineare; esattamente le tre coppie P-only, in questa base A). In un'eventuale formula, le coppie reali usano sinistre `A G` e destre `B G^(−T)` dopo normalizzazione g_j(P)=1. Per W=G⁻¹, riga j w_j, metti `b=(p,q)=w_j B^T K`. Le quattro identità sopra impongono
`w_j ∥ (−p²,q²,−pq)`.
Infatti g_j(k₁),g_j(k₂) devono essere proporzionali a (p,−q), e nessun b può essere zero (annullerebbe la corrispondente riga di W). Sia `V_K=B^T K` e `w(t)=(-1,t²,-t)`. Per i t finiti la propria direzione di b impone **la cubica**
`w(t)·[(V_K)_2−t(V_K)_1]=0`.
Include t=∞ quando la componente p al corrispondente w è zero. Servono tre radici proiettive distinte con b nonzero, altrimenti W non è invertibile (salvo la cubica identicamente zero). La stessa costruzione duale su L dà un secondo test sulle colonne di G. Questo permette di **eliminare il gauge GL3 dalle prove costruttive**, non soltanto una condizione numerica.

## Semplificazione esatta: due tipi e tre nodi fissi

Su V, `S_P(·,k_i)=H(k_i,·)−H(·,k_i)` perché la parte di β_P(k_i,·) non coincidente con β_P(·,k_i) ha supporto Y*, invisibile su V. Calcola i due vettori dalla skew Fourier:

- **Cappi** K: `V_K` ha colonne `c₁e₁,c₂e₂`, con c₁,c₂ nonzero. Nel Fourier normalizzato `c_i=(ω−ω²)ρ_iΓ_i^(1/3)` (o scala equivalente delle basi). Le tre radici sono esattamente 0,∞,`t=−c₁/c₂`. Le corrispondenti sinistre sono `−C₁+Z/t`, `C₂+t Z`, `−Z/t` a scala. Ne segue che esattamente una P-only ha sinistra nulla su X (la **star**), e le altre due hanno restrizioni sui due C_i separate. Per queste ultime anche **la destra e la centrale ristrette a X sono proporzionali alla stessa direzione**: valuta (k_i,x,y) con x,y∈X. Il vero è zero e il centrato è quadrato di quella direzione; l'altro nonstar muore per g,b a k_i e lo star per a|X=0. Rimane `g_j(k_i)a_j(x)b_j(y)+b_j(k_i)g_j(x)a_j(y)` ad un solo posto; i due coefficienti sono nonzero. Azzerando uno degli a_j forza le due proporzionalità. Il duale vale per L cappi su Y.
- **Scambiato** K: piena normalizzazione come sopra e Γ₁=Γ₂=1, `V_K` ha colonne `c e₂,−c e₁`, c=ω−ω², perché (ad es.) `v₁−βu₂=C₂` usando α²=−β. Le tre radici sono **1,ω,ω²**, e tutte le possibili sinistre vedono X. Dualmente a destra per L.

C586 usa questa ricostruzione per una ricerca effettiva delle cinque coppie e delle g centrali, senza rilassare il blocco P. Migliori residui fin qui di ordine 1 con parametri che si allontanano; nessuna formula. Il risultato analitico dei nodi è indipendente dai risultati numerici.
