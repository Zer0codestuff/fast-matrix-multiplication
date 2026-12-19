# C-FMM-328 · Due eccezioni su tre idempotenti: corrispondenza discreta sui kernel
 
Nel caso C326 con F split tridimensionale, due orbite eccezionali sui proiettori P₁,P₂ di rango1, cubo sul terzo Q, considera D off-diagonale e il kernel sinistro delle prime forme traceless delle cinque orbite ordinarie. Esiste r≠0; la slice Q (non aggiornata) impone che r non abbia componenti Y=Q M P, quindi r∈R⊕X, con R=span(E12,E21), X=P M Q e P=P₁+P₂. Duale: s è nel kernel destro e s∈R⊕Y. Sui reali tali kernel sono esattamente rette, perché la traccia quadratica sulla rispettiva restrizione ha un solo indice negativo e, dalla somma dei due aggiornamenti negativi, un vettore nonzero nel kernel deve avere valore strettamente negativo (argomento C326).
 
Scrivi le deviazioni nei due slot eccezionali come triple (u_i,v_i,w_i) con somma zero. I coefficienti pesati di ambedue le orbite sono γ_i=1/3. Per r, le due slice valutate a (r,r) danno
 
`tr(P₁ r²)=tr(P₂ r²)=r₁₂ r₂₁`
 
e quindi le due triple di valori ((u_i(r),v_i(r),w_i(r))) hanno somme dei quadrati uguali (è l'espressione −3/2 di ciascun quadratico). Inoltre tr(r³)=0 per la forma triangolare a blocchi; nella valutazione (r,r,r) le cinque orbite ordinarie e il cubo muoiono, quindi la somma dei prodotti delle due triple è zero. Ne segue, **anche su ℂ**, che le due triple sono l'una l'opposta dell'altra a meno di permutazione, come insiemi con molteplicità: hanno somma nulla, stessi quadratici elementari (da somma dei quadrati) e termini costanti opposti. La stessa identità vale per s nel kernel destro.
 
Conseguenza pratica: se i due kernel sono rette distinte, il sottoramo ha una scelta discreta di due permutazioni di tre elementi per legare le quattro coppie di deviazioni su r,s; non sono due scelte continue indipendenti. Le coincidenze/zeri sono contenuti nelle stesse sei permutazioni, senza stratificazione ulteriore necessaria al vincolo. Non è stato provato che le rette siano distinte in questo ramo, né che la scelta discreta sia incompatibile. C322 è il pilot costruttivo precedente, C327 il caso diverso di F bidimensionale.
