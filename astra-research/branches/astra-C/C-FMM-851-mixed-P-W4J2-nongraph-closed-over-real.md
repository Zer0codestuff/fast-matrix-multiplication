# C851 · W4/J2 non grafico: esclusione integrale su R e Q; operatore diagonale sul kernel raw

Contesto C833/C850, W=4, J=2 (entrambi i Q-active sono anche P-attivi). Qui \(\ker M=D_0\) **non** è un grafico su R. Mostro un vincolo di invarianza valido sopra ℂ, che espelle tutto il ramo reale (e i centri nilpotenti anche complessi).

## Intersezione dei kernel

I due piani M(X), M(Y) sono gli annullatori complementari dei due piani covarianti H(K,.) e H(.,L), come C763, perché W=4 e i margini hanno rango2. Quindi
\(\dim M(X)\cap M(Y)=\dim K\cap L\). Se i due kernel K,L coincidessero (dim2), il loro raw sarebbe il radicale (2D) di \(\Omega|U\); allora U contiene il radicale ambiente e=(0,0,0,1,1) della skew, e e appartiene a M(K∩L). Ma \(Q_e=dv\) dovrebbe annullare U perché \(T(r,r,\cdot)=0\) su D per r∈K∩L, e così v sarebbe identicamente nullo sul raw (non può esserlo perché la binaria è vera). Quindi in caso non grafico \(\dim(K\cap L)=1\) e \(\dim D_0\cap(X+Y)=1\). Indico con r≠0 il comune, interno, e con \(d=x+y\) il dark puramente esterno, x,y nonzero. La proiezione R di D₀ è esattamente \(r^\perp\): ha dim2 e \(\beta_P(r,D_0)=H(r,D_0)=0\).

## Invarianza delle righe e delle colonne

Su D tutte e cinque le ordinarie sono P-attive; denota \(p_i=g_i(P)\ne0,\ \rho_i=g_i(r)/p_i\). Poiché r annulla a,b, su \(\beta_{P+t r}\) la loro famiglia di dyadi non cambia e pesi sono \(p_i(1+t\rho_i)\). Per \(z\in D_0\) il raw è spento già in una gamba, dunque
\(\beta_{P+t r}(z,\cdot)=S_{P+t r}(z,\cdot)\) per ogni t.
Queste righe appartengono allo spazio fisso \(\operatorname{row}S_P\), e fisicamente annullano X (cioè R*+Y*). L'intersezione di questi due spazi ha dim3 perché S_P ha rank5 e la proiezione X rank2 grazie ai due slot Q misti. D'altra parte le righe \(\beta_P(D_0,\cdot)\) sono indipendenti (D₀∩Y=0 per C833), quindi **esauriscono** tale intersezione. Dualmente per le colonne.

In particolare \(S_{P+tr}(d,\cdot)\) con d=x+y è pura Y*: le righe pure Y* nell'intersezione formano l'unica retta \(\mathbb C\,\beta_P(d,\cdot)\), perché la proiezione R del kernel raw ha nucleo esattamente \(\mathbb C d\). Allora \(r x\parallel x\); dualmente \(y r\parallel y\).

Più in generale, in coordinate delle b_i indipendenti, lo spazio
\(E_a=\{(p_i a_i(z))_i:z\in D_0\}\)
è 3D e **invariante sotto il diagonale \(\operatorname{diag}(\rho_i)\)**, per la precedente intersezione e per il coefficiente t della slice. Tale operatore ristretto è coniugato via \(z\mapsto\beta_P(z,\cdot)\) all'operatore \(\mathscr L\) univocamente definito su D₀ da
\[
 \beta_P(\mathscr L z,\cdot)=\beta_r(z,\cdot).
\]
Nelle coordinate iniettive \((z_R,z_X)\), \(\mathscr L\) agisce con \((r z_R,r z_X)\): il prodotto di blocchi \(r z_R\) è traceless perché \(z_R\in r^\perp\). Allo stesso modo l'operatore destro su coordinate \((z_R,z_Y)\) è \((z_R r,z_Y r)\).

**Se r è nilpotente**, \(\mathscr L^2=0\) ma \(\mathscr L\) è diagonalizzabile, essendo restrizione di un diagonale a un sottospazio invariante. Quindi \(\mathscr L=0\), impossibile: \(r^\perp\subset sl_2\) per un nilpotente è il suo Borel, e la moltiplicazione sinistra per r è nonzero sul semisemplice diagonale di quel Borel. Questo esclude r nilpotente su **ℂ**.

## Campo reale

Per una formula reale, r si sceglie reale. Sul suo raw z=M(r), \(Q_z|U=\Omega_z|U=0\) (K∩L e \(r^2\) scalare, come C843). Il caso \(\Omega_z=0\) imporrebbe z=e e U=ker v, escluso. Quindi C827 dà \(Q_z=\tau\Omega_z\) per τ reale usando le coordinate reali implicite (u,w Fourier coniugate). Se v(r)≠0, scala v=1 reali, \(f=\tau,g=-\tau,uw=1/4+3\tau^2\); segue \(\operatorname{tr}(r^2)=-6\tau^2\le0\). Se v(r)=0 e u=w=0 la normale allo skew sarebbe dv, ancora escluso; altrimenti \(uw=|u|^2>0\) e \(\operatorname{tr}(r^2)=-2uw<0\). Poiché l'operatore r possiede la retta propria reale x nonzero trovata sopra, un tale r traceless non può avere norma negativa (autovalori ellittici); resta soltanto il nilpotente, già impossibile.

**Conclusione:** nessun J2/W4 non grafico su R e Q. Sopra ℂ resta solo il comune semisemplice; le due restrizioni diagonali ereditano gli autovalori opposti di r sul piano interno \(r^\perp\) e quello della rispettiva ala sulla retta dark. J2/W4 a grafico e W5 ancora aperti. Il piccolo script del pencil τ è un calcolo opzionale di scouting e non serve alla prova.
