# C832 · Ali singolari piccole: raw2 e raw3 simmetrica integralmente chiuse

Contesto C831, misto grande P e cubo Q, V=R+X, rank M(X)=1 con x₀ raw spento. Rimaneva Type II con d=dim M(V)≤3. Indico \(\Omega=H_P-H_P^t\) e la slice ordinaria S_P.

## d=2

C729 trasferisce la matita offdiagonale con \(u_{\rm o}=a_1-a_2,\ \beta_{\rm o}=a_3\) interni, \(b_1=q\beta_{\rm o},b_2=-q\beta_{\rm o},b_3=qu_{\rm o}\), e \(g_1+g_3=k a_2,\ g_2+g_3=k a_1\) su V. **Tutta** C744 si trasferisce senza modifiche: nessun passo usa i pesi o i raw di tipo doppia tripla.
1. Da \(S_Q=\beta_Q\) hai le due dyadi reverse indipendenti A_j(Y) B_j(X). Dividi j per B_j(x₀)≠0 e =0. I momenti con x₀ (raw spento) forzano tutte le tre centrali P su x₁∈K∩X a zero; quindi T_raw(x₁,x₁,y) vive nel supporto Q i cui B_j annullano x₀. Questo conta anche Q-active eventualmente P-attive perché le tratta come due slot Q senza usare g_j(P).
2. La frontiera positiva con x₀ identifica u_o come normale a chi preserva x₀, con duale N nilpotente di kernel e immagine Cx₀. Per d=2 la proiezione R del kernel raw in V è il duale di span(u_o,β_o), quindi un sollevamento N+x è raw spento. T(N,x₁,y), che è interamente raw, appartiene allora allo stesso supporto Q che annulla x₀, ma vale un multiplo nonzero di yx₀ nel supporto complementare. Contraddizione.

## d=3, S_P simmetrica, F raw nonzero

La prima parte, lineare e di supporti, di C746 si trasferisce: Type II simmetrica dà tutte b P-only nulle su K, quindi \(F|U=\beta^2 L\) a scala con \(\beta,L\) indipendenti, entrambe interne, dove \(U=M(V)\). Nel dettaglio il cubico è singolare lungo M(K), quindi ha fattore doppio da \(A\cap U^*\); inoltre β discende al raw già per C831, quindi è questo fattore. Con \(A_0=a_1-a_2=c b_3+\rho\beta\), una riga di D₀ con componente interna nonzero dà β interna, \(A_0(d_0)=c b_3(d_0)\ne0\). La fattorizzazione cubica impone \(g_2+g_3-\gamma_3 a_1\propto\beta\), \(\rho\ne0\) e \(g_2\equiv L/\rho\bmod b_3\). L'alternante ordinario è a scala \(b_3\wedge\beta\wedge L\), nonzero perché il raw da solo non supporta R*. L'alternante raw sta in U* 3D e contiene β∧L quando nonzero, quindi entrambe β,L appartengono al supporto fisico R*. Per x visibile in X, \(x^\sharp=Mx\ne0\) uccide β,L, e \(H_P(x^\sharp,\cdot)\) è multiplo di β, perché il lato ordinario di X×V è in β.

Il nuovo modello raw usa \(p=f+g,q=f-g\). Siccome Ω|U=0, U contiene e, l'asse p; sul centrato 2D (p=0) le coppie (u,w), (v,q) sono entrambe di rango2 oppure entrambe al più1, per isotropia dei due blocchi simplettici. Il cubico è
\[
F=(3/4) v p^2+F_0(u,w,v,q).
\]
Se v|U=0, isotropia rende u,w proporzionali e il cubico è un cubo puro, o zero: incompatibile con β,L indipendenti e F nonzero. Altrimenti, il coefficiente p² forza β con componente p nonzero; l'assenza p³ impone L centrato, l'assenza p¹ impone β∥p, e allora L∥v e F₀=0. La direzione esterna \(x^\sharp\) ha p=v=0. La riga \(H_P(x^\sharp,\cdot)\propto p\) deve essere zero: il coefficiente p di quella riga è v(x^\sharp)/2=0. Sul piano centrato a v(x^\sharp)=0, la riga simmetrica è soltanto quella di \(-2uw\) (il blocco v² non vede x). Se i due blocchi centrati sono pieni, uw è nondegenere; impossibile. Se entrambi deboli, sono uno a uno indipendenti (per dim2 del piano centrato), e x è direzione puramente Fourier. L'annullamento della riga forza Fourier puro nonzero in esattamente uno fra u,w; allora F₀(x)≠0. Contraddizione.

## d=3, S_P simmetrica, F=0

L'identità \(F=(3/4)vp^2+F_0\) e p indipendente in U danno v|U=0. Segue w=λu, λ³=−1, con u nonzero perché dim U3. L'alternante raw su V è zero (ambedue i wedge hanno il fattore v); quindi l'alternante fisico è interamente ordinario. La prova della matita C729 si trasferisce, perché qui S_P è simmetrico e il cubico ordinario è zero, e l'indipendenza dei tre quadrati costringerebbe i tre g in A, con A≠R*. Risulta esattamente la stessa matita offdiagonale con due fattori puramente interni. Poiché \(H_P|V^2=\beta_P|V^2-S_P|V^2\) è interna e vale \(-2\lambda u^2\), anche u,w annullano X. Per x₁∈K∩X, i primi tre momenti con x₀ di C744 si trasferiscono dando tutte e tre le gambe P nulle su x₁. Quindi T(r,x₁,y) è puramente raw (Q scompare nel verso positivo). Il raw triplet muore in x₁; tra le rotazioni binarie resta solo \(f(x_1)v(y)g(r)\), perché v su V è zero. Rank≤1 in (r,y), contro rango2 fisico per x₁≠0. Contraddizione.

**Residuo:** un'ala raw singolare può sopravvivere soltanto in d=3 Type II con **skew nonzero**, β interna e raw (C732/C831), e la retta r₀ proiettata dal kernel raw nilpotente; oltre alle carte con ali iniettive. Nessun rank22 globale.
