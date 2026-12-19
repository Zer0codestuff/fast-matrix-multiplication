# C-FMM-345 · 7+≤1 con un wedge nullo, gli altri sei attivi, una sola eccezione tripla: impossibile su ℂ

Con C338 (eccezione esattamente binaria) e C320 (nessuna eccezione), questo chiude il bordo con **un unico wedge nullo, i sei wedge veri tutti attivi e al più una vera orbita multi-traccia**. Non riguarda cinque attivi o due eccezioni.

Chiama B la cubica simmetrica dello slot nullo. Su ℂ una cubica binaria o è somma di ≤2 cubi o ha forma (u^2v) (con coefficiente nonzero, u,v indipendenti). Infatti per tre radici distinte una trasformazione proiettiva del binario la porta a x³+y³; una radice tripla è un cubo; una radice doppia non tripla è u²v e non è somma di due cubi indipendenti (avrebbero tre radici distinte). Nel primo caso C344 si applica direttamente, e così pure con slot nullo sostenuto da una sola forma. Supponi quindi B=u²v a scala, di rango3 come cubica.

F è commutativa 3D per C176. Su F³ compaiono solo (B|_F+g^3+h^3), dove g è a scala la direzione centrale dell'eccezione tripla, h la forma del cubo consentito (se assente h=0). Su F² la restrizione di B usa soltanto quadrati/pairings dalle due forme u,v, con uscite nel loro piano; più una uscita per la tripla eccezione e una per il cubo.

## F locale
Come in C338, dopo aver scritto B come somma di tre cubi, Alder–Strassen impone esattamente cinque termini su F² senza uscite fuori F. I quattro cubi si annullano sul radicale di dimensione2, e la sola uscita quadrata dell'eccezione non può dare rango2 alla moltiplicazione per I sul radicale. Impossibile.

## F=ℂ × duali
Sia n un generatore del radicale (n²=0). La traccia cubica su F è (2x^3+y^3), supportata dal piano semisemplice E₀=⟨x,y⟩ che annulla n. Poni E=span(u|_F,v|_F).

Se dim E≤1 e (B|_F
e0), il Fermat binario è somma di tre cubi (l'uno di B, g³, h³). Le loro tre direzioni non possono essere indipendenti: altrimenti il supporto della cubica ha dimensione3 (per esempio con le tre direzioni duali, le derivate sono tre quadrati indipendenti). Perciò ogni direzione centrale sta in E₀, e nI=n è impossibile. Se (B|_F=0), g,h devono generare E₀; quindi soltanto B può contribuire alla moltiplicazione con n. Poiché le due forme di B sono proporzionali su F, tutta questa moltiplicazione ha forma (λ(n)λ(f)S). Non può soddisfare contemporaneamente nI=n e n²=0.

Se dim E=2, B rimane di rango3 binario non degenere di tipo u²v sulla restrizione. Differenzia (B|_F+g^3+h^3) lungo n. La somma è costante lungo n, dunque (g(n)g^2+h(n)h^2inoperatorname{Sym}^2 E).
- Se g(n)=h(n)=0, allora anche u(n)=v(n)=0 (la cubica B è concisa su E); impossibile nI=n.
- Se g(n),h(n) sono entrambi nonzero e g,h indipendenti, il supporto del quadratico è esattamente span(g,h). Stanno dunque in E, poi E=E₀ perché è il supporto della cubica risultante. Contraddice la valutazione in n.
- Se g,h proporzionali e g(n),h(n) nonzero, combina i loro cubi. Se non si cancellano, la stessa derivata impone g,h∈E e così E=E₀. Se si cancellano, u(n)=v(n)=0, e g,h hanno una sola direzione centrale λ. Su n×F soltanto l'uscita quadrata aggregata (λ(n)λ(f)S) può agire. Contraddice nI=n, n²=0.
- Se esattamente una valutazione è nonzero, diciamo g(n)≠0, la derivata impone g∈E. Se h∈E si ricava E=E₀, impossibile. Se h∉E, il supporto della somma di (B|_F+g^3) e di h³ è la somma diretta dei loro supporti, deve avere dimensione2, e quindi (B|_F+g^3) ha al più una forma attiva, diventando un cubo (o zero). Questo renderebbe (B|_F) somma di al più due cubi, impossibile.
Concluso il tipo duali.

## F diagonale
La traccia cubica è (x^3+y^3+z^3). Se dim E≤1, (B|_F) dev'essere un cubo nonzero e i tre nodi sono necessariamente tre coordinate distinte (rango tre, direzioni duali). Inoltre gli output effettivi dei tre nodi su F² appartengono a F poiché i tre quadrati sono indipendenti. Per B si possono normalizzare u=P_i+w, v=P_i−2w, perché l'output effettivo è (2u+v)/3=P_i. La sua slice sul vertice i aggiorna D mediante −w⊗w, e la sua parte cubica su D è −2w³. Il cubo semplice è esattamente P_j, la tripla eccezione ha media esattamente P_k, con i,j,k distinti. Si applica la prima parte di C343: sul kernel comune delle cinque ordinarie w(r)=0 implicherebbe r=0, e stesso a destra; l'aggiornamento rank1 impone quindi w sia nell'uscente sia nell'entrante del vertice i, impossibile.

Resta dim E=2. Il rango binario centrale è 3. Sia n la direzione (nonzero) che annulla E.
- g,h non possono essere entrambi in E (Fermat è 3D). Se uno solo dei due cubi è fuori E, differenziare lungo n mostra che la derivata di Fermat ha rango1, dunque quel cubo è su un asse coordinato, e E è il piano degli altri due assi.
- Se entrambi sono fuori E e proporzionali, si possono combinare. Cancellati non danno supporto3; non cancellati danno un cubo isolato come sopra, e in tal caso B sarebbe il Fermat binario, di rango2.
- Se entrambi sono fuori E e indipendenti, la derivata di Fermat ha rango2, quindi n ha esattamente due coordinate nonzero, diciamo x,y. Le forme g,h giacciono in span(x,y), mentre E=span(z,ℓ) con ℓ∈span(x,y). I termini di B contenenti z devono dare esattamente z³, così (B|_F=z^3+cell^3) è di rango≤2: escluso.

Resta il caso con un solo cubo fuori E, su asse isolato, e l'altro, forma (a∈E), nel piano binario. Il binario (B|_F) è (u_F^2v_F) con u_F,v_F indipendenti. La forma a non è proporzionale a u_F: altrimenti (B|_F+a^3) continuerebbe ad avere radice doppia, ma deve essere un Fermat binario, con tre radici distinte. I coefficienti quadratici di B su F² sono (u_F^2,u_Fv_F), con uscite v e u (a scala nonzero); più (a^2) e il quadrato dell'asse isolato. Questi quattro quadrati/forme quadratiche sono indipendenti (il coefficiente (v_F^2) in (a^2) è nonzero); quindi **tutte le loro uscite appartengono a F**, inclusi u,v, il cubo semplice e la media dell'eccezione tripla. Dunque su D la cubica binaria e il cubo sono entrambi assenti e l'unico aggiornamento è la tripla eccezione con media pura F. La prova finale di C339 usa soltanto tali assenze e le cinque coppie ordinarie: se il nodo dell'eccezione ha due coordinate nonzero, il relativo aggiornamento sulle due slice di un kernel comune avrebbe supporti entranti disgiunti; se è puro, il kernel r sta nella compressione uscente e somma dei quadrati più prodotto nullo annullano le deviazioni. Contraddizione.
