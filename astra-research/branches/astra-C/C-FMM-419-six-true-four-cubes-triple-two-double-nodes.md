# C419 · Tripla eccezione isolata su un asse e due nodi di cubi doppi: impossibile

Nel caso p6+4 con F diagonale, un'unica tripla eccezione e cinque contributi centrali nonzero su tre nodi, qui tratto la partizione (1,2,2) in cui il singleton è la tripla eccezione. I tre nodi sono precisamente gli idempotenti P₁,P₂,P₃ (direzioni duali a una base di Fermat), e i rispettivi output aggregati su F² puri. Quindi i due cubi a ogni nodo doppio hanno deviazioni collineari di somma pesata zero, e le modifiche sono
`H₁=H_0` (ciclico centrato, rank2 sui medesimi supporti U), `H₂=κ z², H₃=η w²`,
κ,η≠0. Sul D³ la tripla eccezione è centrata e i due nodi doppi danno rispettivamente multipli di z³,w³. Se z oppure w è zero, i due relativi cubi si fondono in uno già puro: C344. Assumi entrambi nonzero.

## Cinque coppie indipendenti e separazione
Nei kernel K,L delle cinque ordinarie, la coppia di valutazioni (z,w) è iniettiva: se entrambe nulle in r∈K, β₂(r)=β₃(r)=0 e r nella compressione uscente di 1; allora quadratica e cubica dell'eccezione annullano le tre deviazioni (somma, somma dei quadrati e prodotto zero), e β₁(r)=0 implica r=0. Duale per L. Inoltre z non può essere nonzero in entrambi i kernel, perché altrimenti z∈I₂∩O₂; analogo per w. Poiché i due kernel sono nonzero, ne segue (scambiando 2 e 3) z|K=0, z|L≠0, w|L=0,w|K≠0. Le dimensioni sono 1 e le coppie indipendenti. Anche (z∈O₂,w∈I₃).

Poni a,b,c,d,e,f=12,21,13,31,23,32. Le slice S₂,S₃ hanno rango2 con supporti rispettivi (O₂×(I₂+⟨z⟩)), ((O₃+⟨w⟩)×I₃). Se condividessero una coppia, il fattore sinistro stando in O₂ e in O₃+w richiederebbe (w∈O₂+O₃); con w∈I₃, w sarebbe puro e. Sul destro, analogo z puro e. Ma z,w non sono proporzionali dalle differenti valutazioni sui kernel. Dunque sono quattro coppie disgiunte più la quinta R₁ solo sul nodo 1.

Se r∈K, β₂(r)=0, quindi r ha coordinate solo a,c,d,f. Per w=w_c c+w_e e, la valutazione (w(r)=w_c r_c) nonzero implica r_c≠0, quindi β₁(r)≠0. Duale s∈L ha solo coordinate b,d,a,f, e z=z_b b+z_e e con z_b s_b≠0 → β₁(·,s)≠0. Confrontando i supporti comuni nonzero fra β₁ e H₁ e annullando r,s, rank S₁≤2 come C395. Dunque S₁ usa al più una coppia q degli altri gruppi, e (A=β₁-q=H₁+R₁).

## Selezione della coppia q
- Se q=0, il rango di A è2. Poiché H₁ ha lo stesso piano U 2D dai due lati e O₁∩I₁=0, le dimensioni in cui U esce dai due supporti sommano almeno2. Ma Sylvester su β₁−H₁ rank1 impone somma≤1, impossibile.
- Se q viene da S₂, ha sinistra l∈O₂ e destra r in (I₂+⟨z⟩), con parte I₂ nonzero. Quindi rank A=3 e, per saturazione, (U⊂(O₁+⟨l⟩)cap(I₁+⟨r⟩)). Scrivi (r=x(a-kappa z_b z)+y(f-kappa z_e z)). Se y≠0, l'intersezione al più retta (f solo nel supporto destro). Così y=0. Modulo b,d, il supporto destro è allora la linea (a-kappa z_b z_e e). L'intersezione 2D richiede che entrambe le forme a,l (sinistre, le uniche senza c) stiano in questo supporto destro. Ne segue (z_b z_e=0) e l pura b. Poiché z_b≠0, z pura b. L'intersezione è il piano interno ⟨a,b⟩, dunque U interno, e A−H₁=R₁ deve essere c⊗d (la parte esterna di A è solo c⊗d, quindi la parte interna del residuo rank1 è nulla).
  Sul ciclo corretto 12,23,31, nessun nonordinario contribuisce: U interno, z sostenuto da O₂ e w da I₃, ciascuno vede al più un arco. R₁ è nella direzione invertita. Il gruppo 2 chiede uscente 2 seguito da una coordinata in I₂+O₂; l'arco successivo è invece fra gli altri due vertici. Il gruppo 3 chiede entrante 3 preceduto da una coordinata in O₃+I₃, mentre l'arco precedente è fra gli altri due vertici. Tutto zero, contraddizione.
- q da S₃ è duale.

Quindi questa partizione dei cinque contributi centrali non è possibile. Restano triple ripetute con due cubi sullo stesso nodo, nodi 2+2 in cui uno contiene l'eccezione, e altre configurazioni contate in C418.
