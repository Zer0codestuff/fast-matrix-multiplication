# C868 · J1 singolare: carte a base orientata chiuse; J2 non grafico: iniezione centrata

Contesto W5, due ali iniettive, C867. Tutte le esclusioni di maschera qui sono reali/razionali.

## J1: il puro f con b_P|R pieno è incompatibile, anche se a_P|R perde rango

Prendo \(x_0\) l'asse Q-only con M(x₀)=f₀e_f, f₀≠0, garantito da C867 su almeno un lato. Assumo **solo** che le tre \(b_i|R\) P-only formino una base. Allora \(\alpha_5\) non è nello span delle b_i, e nessuna loro combinazione nonzero è pura Y*. Inoltre \(M(X)\) **non contiene e_g**: infatti se \(M(x)=c e_g\), c≠0, la riga raw H(x,.) è zero e anche la riga della dyade Q mista (a_Q(X)=0). Perciò \(S_0(x,\cdot)=\beta_P(x,\cdot)\) è una pura Y* nonzero, impossibile. Queste sono esattamente le due proprietà ottenute con Schur globale in C863. La colonna P di x₀ forza b_i(x₀)=0 come là, poiché β₄(x₀)=0 e la famiglia a_i è indipendente.

I passaggi di maschera C835–C838 richiedono le b_i indipendenti su V=R+X (qui già una base su R) e le a_i indipendenti su V (C825: le due a_Q annullano V, le tre P-only hanno kernel K dim2 in V). Non serve una base a_i su R. La maschera è dunque di uno o due:
- Uno: C858/C863 impiega che M(X) non possa essere il piano f,g, già provato, per trovare il sollevamento puro-g del nilpotente. Le due normali \(b_i|R\) sono indipendenti, dunque i due Borel sono distinti; la chiusura del caso distinto C858 non usa a_i|R come base, usa soltanto la loro indipendenza su V. Nel margine sul sollevamento x∥x₀ la Q mista non contribuisce perché β₄(x₀)=0.
- Due: se la normale vede X, il taglio V₀ proietta R pienamente; la derivazione dell'identità cubica come in C859 rende ogni vettore raw-spento radicale di G su V₀, dunque la sua parte R è zero e poi il vettore è zero per iniettività su X. Questo giustifica l'iperpiano 4D senza ipotesi grafica. Se la normale annulla X, C858/C863 trasferiscono C840/C841; l'esclusione di e_g nel piano W₀ viene dal pairing locale \(2h\otimes h+f_0 a_1\otimes v\) e v attivo, e i due assi Q separano nel momento finale grazie a g₅(x₀)=0. Di nuovo non occorre che a_i|R siano tutte una base.

Quindi in J1 **un asse Q-only puro f obbliga b_P|R singolare**, e un asse puro g obbliga a_P|R singolare, su R/Q.

Se D₀ è un grafico, ciascuna famiglia interna ha almeno rango2: le righe e colonne di D₀ forniscono esattamente il duale di \(\mathrm{proj}_R D_0\), piano, e le Q annullano R. Se entrambe perdessero rango, la stessa normale interna annullerebbe entrambe, contro \(K\cap L=0\) (C861, valido W5 indipendentemente da J). Dunque **nel J1 grafico singolare c'è esattamente un asse Q-only puro e questo deve essere sul lato della famiglia interna deficiente**. Se entrambi gli assi Q-only fossero puri, la carta grafica è esclusa. Resta la carta grafica con un solo asse orientato così.

## J1 non grafico con due assi puri: v non può essere cieco sulle ali

Nel non grafico \(\dim D_0\cap E=1\) (C864), e una sua retta dà una pura Y* nello spazio riga di S_P, oltre alla pura X* dovuta alla singola Q mista; duale per colonna. Poiché rank S_P=4, entrambe le famiglie interne hanno rango≤2 e forniscono una retta interna nonzero \(r\in K,s\in L\). Se i due assi Q-only sono puri f,g, le immagini M(X), M(Y) hanno una retta comune con centrata nonzero, e u,w,v su E sono multipli della medesima χ. Se \(v|E=0\), i puri g/f danno v(r)=v(s)=0. Il lemma timelike di C865 si trasferisce senza ipotesi J0: su K,L usa solo l'uguaglianza dei margini con β_P, realtà e \(K\cap L=0\); C849 impedisce che v puramente interna annulli un intero kernel. Entrambi r,s sono dunque strettamente negativi. I due margini alle ali impongono le fasi opposte ±π/6 come C865, e la loro Gram degenere forza r∥s, contraddizione. Resta il caso con due assi e v attivo sulle ali, o un solo asse.

## J2: le tre forme centrate sono già indipendenti sulle ali

Da C867, se un covettore \(h\) nonzero in \(\langle u,w,v\rangle\) fosse puramente interno, \(B^{-1}h=B^{-t}h=G_R^{-1}h\) sarebbe simultaneamente in K e L (le due famiglie raw contengono h e le due Q annullano R). C861 lo vieta. Dunque la restrizione di \(\langle u,w,v\rangle\) a E ha rango esattamente3. Nel J2 non grafico \(M(E)\) ha dimensione3 (C864), perciò le coordinate centrate parametrizzano completamente M(E). f,g su E sono combinazioni uniche di u,w,v, e nel modello intero le differenze da tali combinazioni sono due covettori puramente interni indipendenti. Questa riduce la non grafica a una carta effettiva 3+2. Nessun rank22 globale.
