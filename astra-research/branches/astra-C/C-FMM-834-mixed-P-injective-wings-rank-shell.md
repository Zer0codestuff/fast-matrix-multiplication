# C834 · Due ali iniettive: guscio di rango e radicali delle carte residue

Contesto C833, ripetizione mista sul P grande. Su D=R+X+Y la raw M è iniettiva sulle due ali. Sia W=dim M(D)≤5, J il numero di slot Q-active anche P-attivi (0,1,2). Poiché le ordinarie sono indipendenti in entrambe le famiglie (C825), rank S_P=3+J, e la parte Q sulle direzioni reverse Y×X è diagonalizzabile in basi duali della slice Q.

## Ranghi universali

H_P(K,.) e H_P(.,L) hanno rango 2 e coincidono con beta_P sui rispettivi margini. Poiché H_P(K,X)=0, il piano M(X) sta nell'annullatore destro di due covarianti indipendenti; analogamente alla sinistra per Y. Quindi **W≥4**. Le righe di S_P lungo D₀=ker M sono indipendenti perché D₀∩Y=0 e coincidono con beta_P(D₀,.), che annulla X. Analogamente per le colonne. Di qui
rank H_P(D,X) ≤ W+J−4, e rank H_P(Y,D) ≤ W+J−4.
Sono i due analoghi C764 validi anche in presenza degli slot misti.

**rank H_P ≥3** anche con J>0. Se rank H_P=2, le righe H_P(K,.) e le colonne H_P(.,L) esauriscono i rispettivi supporti, dunque H_P(D,X)=H_P(Y,D)=0. Ne segue che S_P ha i supporti fisici (R*+X*, R*+Y*) e quindi nessuno slot Q-active può essere P-attivo per indipendenza, cioè J=0. Allora tutte le b ordinarie P-only annullano X e le a P-only annullano Y. Su X³, e analogamente Y³, nessuna ordinaria contribuisce (compresi gli slot Q), quindi F raw è zero, e H_P|X²=0. L'argomento C824 vale a qualsiasi peso P: su X∩ker v, F=H_diag=0 implica u=w=0. Se v|X≠0, u,w|X sono multipli di v e le righe e colonne di H|X²=0 fanno anche f,g multipli di v, contro iniettività. Perciò v=u=w=0 su X, analogamente Y; M(X)=M(Y)=span(e_f,e_g). Poiché H_P(D,X)=0 e M(X) contiene e_g, dalla colonna di e_g, precisamente v, segue v|D=0. La binaria avrebbe la gamba inattiva identicamente zero anche su F, assurdo. Rank H_P<2 era già vietato dal margine K.

## Classi finite risultanti

- W=5: il pairing ha rank4 con radicali destro e_f e sinistro e_g. Se J=0, i due ranghi esterni sono esattamente 1 e rispettivamente e_f∈M(X), e_g∈M(Y). Nella slice ordinaria, le tre b P-only ristrette a X (risp. a a Y) formano uno spazio di rango1.
- W=4, J=0 è interamente escluso dal guscio.
- W=4, J=1: H ha rank **3** e i due ranghi esterni sono 1; il radicale ristretto destro è in M(X), quello sinistro in M(Y).
- W=4, J=2: H può avere rank 3 o 4.
- Su W=4, scrivendo M(D)=ker ℓ nell'ambiente 5D, H è invertibile precisamente se ℓ_fℓ_g≠0. Se esattamente uno di ℓ_f,ℓ_g è zero, il rango è 3 per rimozione di una direzione radicale dal quoziente opposto. Se entrambe sono zero (i due radicali ambientali appartengono all'iperpiano), il rango scende a 2 precisamente quando ℓ_uℓ_w=0: nel pairing ambiente tra i due quozienti 4D, la contrazione inversa della coppia delle due condizioni di iperpiano è −ℓ_uℓ_w/2, in quanto la soluzione per il covettore ℓ ha v(z)=0. Quest'ultimo caso è escluso sopra.

Non si esclude ancora W5. Nessun rank22 globale.
