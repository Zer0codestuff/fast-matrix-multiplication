# C831 · Asse singolare raw≤3: riduzione al tipo II con S di immagine ≤2

Contesto misto grande P C825; V=R+X, un x₀ raw spento. C727 trasferisce l'esclusione dell'intera ala spenta (i passi usano solo raw spento su ogni x). C829/C830 escludono dim M(V)=4, dunque d=dim M(V)∈{2,3} in caso singolare, poiché K inietta come piano. Poni U=M(V)⊂E, B=span delle b P-only ristrette a V.

## Rango B≤1 escluso anche qui

Segue C728 fino alla classe raw isotropa: d=3 e B rank1, perché D₀=ker raw in V proietta su R con dimensione 4−d e il margine della slice P su D₀ dà la metrica fisica. D₀=⟨x₀,z₀⟩ con r₀=proj_R z₀ nonzero. Le riga e colonna della slice ordinaria S_P in z₀ sono lo stesso covettore η=tr(r₀·), nonzero. Per rango 1, S_P=η²/tr(r₀²) e tr(r₀²)≠0; dunque tutte b_i|V annullano X e K (η sta anche in span a_i|V). H|U è simmetrica di rango 2 e Ω|U=0.

Come in C728, il wedge raw su U deve essere zero: sulle due gambe K e una V le ordinarie spariscono, perché sia a sia b P-only annullano K. Se K proietta con rango2 su r₀^⊥, l'ordine alternante fisico con z₀ sarebbe nonzero mentre il raw muore su z₀. Se K proietta con rango≤1, il fisico è zero: un volume raw nonzero su U non potrebbe annullarsi su M(K)²×U, essendo M(K) un piano. Quindi il wedge raw è zero.

U è isotropo massimo 3D e contiene e nella coordinata p=f+g, radicale di Ω. In coordinate (u,w,v,p,q=f−g) il wedge raw è somma di un multiplo di v∧u∧w e del termine binario −p∧v∧q/2. Inserendo e nella condizione wedge nullo, ricava \(v\wedge q=0\) su U; l'isotropia di Ω forza \(u\wedge w=0\). Modulo e le due coppie di proiezioni devono quindi avere rango esattamente uno ciascuna e indipendenti. Scrivi \(u=u_0 a,\ w=w_0 a,\ v=v_0 b,\ q=q_0 b\) su U. La diagonale di H vale \(-2u_0w_0a^2+v_0^2b^2/2+p v_0 b\). Per avere rango 2 serve v₀≠0, e allora il blocco p,b è invertibile, quindi u₀w₀=0. Il radicale comune è la retta Fourier pura a. L'ala visibile X/Cx₀ cade in tale radicale perché S_P(V,X)=S_P(X,V)=0. Ma il cubico raw è nonzero su quel Fourier puro, mentre su X³ sia il fisico sia le ordinarie muoiono. Contraddizione.

## Riduzioni riusabili senza cambiare dimostrazione

- C695 impone rank B≤2 e supporto α=(a_i(x₀)) di cardinalità ≥2. Quindi qui rank B=2.
- d=2: il lemma C729 dipende solo da iniettività di K, cubica e skew nulli su M(K)=U, e dal fatto elementare che un tensore ciclico di ordine 3 su un piano è simmetrico. Si trasferisce integralmente: la sola slice ordinaria offdiagonale di C729, supporto α due, fattori interni.
- d=3: se supporto α tre, C695 dà B|K=0. Da qui C731 trasferisce tutta la contraddizione: Ω|U=0, il cubico raw è nullo oppure divisibile per il quadrato della forma che annulla M(K), e il supporto di un'eventuale 3-forma raw è U*. Non serve usare due triplette. Quindi supporto α due.
- La carta I cade in d≤3 con la prima parte di C732: il collasso tangente, la normale Borel isotropa e una riga di D₀ con componente interna nonzero danno la stessa contraddizione; se a₃,b₃ dipendenti, l'alternante dovrebbe essere raw e U* non può essere R*.
- Nella carta II, si riusa **tutta** C830 se dim M(S)≥3 per S=ker β: C830 usa dim M(V)=4 soltanto per ricavare quest'ultima disuguaglianza. Quindi con d=3 rimane solo β che discende al raw e dim M(S)=2. L'ala d=2 resta con la matrice offdiagonale di C729.

Questo non chiude ancora la carta II in d≤3 né le ali entrambe iniettive. Per d=3 lo skew nonzero riduce inoltre β a covariante interna nilpotente tramite la prima parte di C732 (non trasferire invece il suo lemma successivo sul cubico zero senza nuova prova).
