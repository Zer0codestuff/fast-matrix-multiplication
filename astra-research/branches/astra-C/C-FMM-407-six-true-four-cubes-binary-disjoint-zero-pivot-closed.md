# C407 · Binaria p6+4, regime S₂/β₃ disgiunto: il pivot nullo è impossibile

Assumi il residuo C385/C395 con z fuori O₂,I₂, S₂ e β₃ senza coppie condivise. Scrivi (S₁=β₁-H₁), (H₁=v⊗w+w⊗u+w²). I kernel ordinari r,s sono rispettivamente in O₁ e I₁ come vettori. Qui escludo (c_0=β₁(r,s)=0), non gli altri pivot. Usa lettere a,b,c,d,e,f per 12,21,13,31,23,32.

Poni M=β₁(·,s) e L=β₁(r,·). Sono nonzero, collineari rispettivamente alle proiezioni di z su O₁ e I₁ (C395, perché c₀=0). Se w(r)=0, da H₁(r,·)=L segue w∈I₁ e v(r)≠0; da H₁(r,s)=0 segue w(s)=0, quindi w∈O₁ per la relazione duale nonzero, impossibile. Pertanto riscalando i generatori w(r)=w(s)=1. Le identità cubiche+quadratiche di C331 sui due kernel danno, separatamente, u+v+w=0 e 3uv=w², dunque ciascuna coppia di valutazioni (u,v) sono le due radici di (t²+t+1/3). Essendo H₁(r,s)=0, (u(s)+v(r)+1=0), e le valutazioni relative si accoppiano. In particolare (u=L+k w, v=M+k' w) con (k+k'+1=0). Dunque (H₁=M⊗w+w⊗L).

Prendi (A∈O₁) con A(r)=1 e (B∈I₁) con B(s)=1. Si ha (β₁=A⊗L+M⊗B+t_0M⊗L), quindi
`S₁=(A-w)⊗L+M⊗(B-w+t₀L)=U⊗L+M⊗V.`
Ha rango2: U∥M darebbe w∈O₁ e quindi w(s)=0; V∥L darebbe w∈I₁ e w(r)=0. Di conseguenza S₁ usa esattamente due coppie, scelte tra i gruppi disgiunti 2 (tre coppie di S₂) e 3 (due di β₃).

Non può usarne due di 3 (M∈O₁ non è in O₃), né due di 2: in quel caso M∈O₂+⟨z⟩ e L∈I₂+⟨z⟩, con le loro direzioni pure O₁,I₁; ne segue z∈span(a,b). Ma r e s allora sono rispettivamente E13,E31 a scala, e c₀≠0. Dunque una coppia per ciascun gruppo.

Decomponi le forme sinistre nei due gruppi (O₂+⟨z⟩,O₃), le destre in (I₂+⟨z⟩,I₃). I blocchi incrociati di S₁ sono zero. Si ha M₂,L₂≠0 per purezza O₁,I₁; anche M₃,L₃≠0, altrimenti il blocco nullo (U₃⊗L₂+M₃⊗V₂=0) o quello duale annullerebbe il contributo del gruppo 3. Pertanto (U₂=t M₂,U₃=s M₃,V₂=-s L₂,V₃=-t L₃), con s≠t per il rango2. Poiché (Mpropto z_{O₁}=z-z_{O₂}-z_{O₃}) e (U=A-w), risulta (w_{O₂}=0) e (w_{O₃}) multiplo nonzero di (z_{O₃}). Dal lato destro analogamente (w_{I₂}=0) e (w_{I₃}) multiplo nonzero di (z_{I₃}). Quindi w ignora a,b,e,f, cioè è in span(c,d); entrambe le componenti sono nonzero perché w(r)w(s)≠0. Ciò forza (z_e=z_f=0) e (z_c z_d≠0). Le forme z,w,u,v sono tutte incidenti al vertice1 (u e v differiscono da L e M per multipli di w). Il gruppo 3 ha la coppia condivisa d⊗c (M₃ e L₃ pure) e l'altra f⊗e.

Ora fissa il primo argomento E23 e restringi gli altri due alla stella1, span(E12,E21,E13,E31). Tutti i nonordinari muoiono, non vedendo E23. Delle ordinarie del gruppo 3, f⊗e muore (f non vede nessuno degli argomenti), e d⊗c dà un suo mero multiplo. Il gruppo 2 ha forme y in span(b,e,z), forme z in span(a,f,z). Se il primo argomento occupa la forma centrale, il contributo riga è in span(b,z). Se occupa una y, la gamba z entra in riga ed è in span(a,z). Se occupa una z, si annulla (non vede E23). Proiettando le righe modulo span(a,b,z) resta soltanto il possibile prodotto d⊗c. Ma la vera slice è d⊗a, e la proiezione di d non è zero perché z_c≠0. Colonne a,c indipendenti, contraddizione.

Resta il regime disgiunto con (c_0
e0) (incluse le valutazioni nulle di w su uno dei due kernel), oltre a z∈O₂/I₂. Il caso con condivisione è già chiuso in C406.
