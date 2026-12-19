# C412 · Chiusura del regime disgiunto 3+2 nel residuo binario p6+4

C407 esclude (c_0=eta_1(r,s)=0). Mantieni z fuori O₂/I₂ e S₂ senza coppie condivise con β₃. Rimane (c_0
e0). In notazione a,b,c,d,e,f=12,21,13,31,23,32, i modi 2 e 3 delle cinque ordinarie si dividono nei blocchi
(L₂=O₂+⟨z⟩, L₃=O₃, R₂=I₂+⟨z⟩, R₃=I₃).
Metti (a_0=z_{O₁}
e0,b_0=z_{I₁}
e0). I loro pezzi nei blocchi sono (a_2=z-z_{O₂},,a_3=-z_{O₃}) e (b_2=z-z_{I₂},,b_3=-z_{I₃}). Elimina il pivot (M⊗L/c₀), con M=β₁(·,s), L=β₁(r,·), comune a β₁ e H₁. Ne segue
`S₁=γ a₀⊗b₀+η y⊗q,qquad γη≠0.`
Le componenti incrociate di questa matrice devono essere zero.

### Forme y,q
Se w(r),w(s) sono entrambi nonzero, normalizzali a 1. Le due quadrature/cubiche di C331 sui kernel danno u(r),v(r) radici di t²+t+1/3, e lo stesso su s. Poiché (c₀=v(r)+u(s)+1
e0), v(r)=u(s) è una stessa radice t. Allora (u=L+t' w, v=M+t'w), altra radice t', e
(H₁=M⊗w+w⊗L-c₀ w²).
Quindi (y=w-M/c₀, q=w-L/c₀), e η=c₀. Se w(r)=0, w∈I₁ e w(s)≠0; normalizza w(s)=1. Si ha L=c₀w, (v=M+	heta w), e le forme residuo sono (y=w, q=u+(	heta+1)w) (a segno), con u∈q+⟨w⟩. Il duale se w(s)=0: w∈O₁, q=w, y differisce da v per multiplo di w, u∈I₁+⟨w⟩. Entrambe nulle è impossibile da w∈I₁∩O₁.

### Slice che darà la contraddizione
Quando z sta nella stella 1, non ha e,f. Se (d
otinlangle a,b,zangle), prendi la slice in E23 sugli ultimi due argomenti nella stella 1, poi proietta la riga modulo (langle a,b,zangle) e la colonna modulo ⟨d⟩. I prodotti del gruppo 2 muoiono: se E23 entra nella forma centrale la riga è in ⟨b,z⟩, se entra nella gamba sinistra la riga rimanente è in ⟨a,z⟩, e la gamba destra non vede E23. I prodotti del gruppo 3 danno al più un multiplo di d⊗c: con E23 nella gamba destra, la gamba sinistra va in colonna ⟨d⟩ e viene eliminata, e la gamba sinistra non vede E23. Questi argomenti non richiedono una base speciale del gruppo 3. La vera slice è d⊗a, impossibile nella proiezione se i nonordinari muoiono. Vale anche il duale (E32 dopo scambio/trasposizione).

### a₃,b₃ entrambi nonzero
Dai due blocchi incrociati si ha (y₂=t a₂,y₃=s a₃,q₂=u b₂,q₃=v b₃), con (tv=su=-γ/η
e0). Se w(r)=0, y=w∈I₁ non ha componente O₁, ma y₂=t a₂ ce l'ha nonzero, y₃ no: impossibile. Duale per w(s)=0. Dunque y=w−M/c₀ e q=w−L/c₀. Ne segue (w_{O₂}=w_{I₂}=0), dunque w è in span(c,d); e (w_{O₃}=(s-t)a₃, w_{I₃}=(v-u)b₃). Se s=t, allora v=u e S₁=0 (tutti i coefficienti nei due blocchi e quelli incrociati si cancellano). Ma S₁=0 imporrebbe H₁=β₁ con w nei due supporti disgiunti, impossibile. Quindi s≠t e u≠v, e z_e=z_f=0, z_c z_d≠0. Tutte le forme u,v,w dell'eccezione stanno nella stella 1, i nonordinari muoiono nella slice E23. Inoltre d non appartiene a ⟨a,b,z⟩ perché z_c≠0. Applica la contraddizione della slice.

### Soltanto a₃=0, b₃≠0 (l'altro caso è duale)
z_d=z_f=0, z_{I₁} è pura b nonzero, dunque s∥E31, M∥c. Dai blocchi incrociati (y₂) multiplo nonzero di a₂, (q₃) multiplo nonzero di b₃, e (y₃⊗q₂=0).
- Se w(r),w(s) nonzero, y=w−M/c₀ ha y₃≠0 (w(s) dà componente d nonzero e z_{O₃}=0). Quindi q₂=0, w in I₁+I₃; inoltre w=M/c₀+y₂+y₃ in O₁+O₃. Dunque w usa solo c,d e (q₃) non vede e: da (q₃∥b₃), z_e=0.
- Se w(r)=0, y=w∈I₁, impossibile perché y₂ impone componente O₁ nonzero, come prima.
- Se w(s)=0, w∈O₁, q=w. In R₂+R₃ il suo coefficiente lungo z è zero (w non ha I₁, z_{I₁} è b nonzero), quindi q₃ è collineare a c e z_e=0. Inoltre v sta in span(y,w)⊂O₁+O₃ e non vede e, u∈I₁+⟨w⟩ pure non vede e.
In tutti i sottocasi residui z sta nella stella 1 e z_d=0, dunque d∉⟨a,b,z⟩. Le nonordinarie non vedono E23. Contraddizione come sopra.

### a₃=b₃=0
z∈span(a,b) con entrambe le componenti, quindi r∥E13,s∥E31, M∥c,L∥d. La prima rank1 di S₁ non ha blocchi incrociati. Per y⊗q nonzero, gli incroci zero implicano y,q entrambi nel gruppo 2 oppure entrambi nel gruppo 3.
- Se w(r),w(s) nonzero, y=w−M/c₀ ha componente d nonzero, quindi non sta in L₂=span(a,b,e). Pertanto y∈O₃,q∈I₃, w∈span(c,d,f)∩span(c,d,e)=span(c,d). Tutti i nonordinari sono nella stella 1, e la slice E23 contraddice.
- Se w(r)=0, y=w∈I₁ con componente d nonzero, quindi y∉L₂, e ancora y∈O₃,q∈I₃, ora w pura d. Le forme v,w sono nella stella 1, e u∈span(q,w) può vedere E23. Nella slice E23 il suo unico contributo eccezionale starebbe nel blocco v⊗w, con colonna pura d, eliminata. I cubi non vedono E23. Contraddizione per la stessa proiezione. Duale per w(s)=0.

Si chiude dunque tutto il regime z fuori O₂,I₂, anche con condivisione (C406). Per p6+4 con eccezione binaria sopravvive solo la ripetizione su altro nodo con (z∈O₂) oppure (z∈I₂) e H₁ rank2.
