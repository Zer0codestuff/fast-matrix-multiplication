# C847 · W4/J1 non grafico: il centro semisemplice forza una slice rank1 raw

Contesto ultimo W4/J1 dopo C846: U contiene e_f,e_g, K∩L è una retta interna semisemplice e il kernel raw non è un grafico. Scrivo \(\ell=u+w+\kappa v=0\) su U dopo fase. Come C843, scelgo il comune \(r\in K\cap L\) con \(M(r)\) di coordinate \(u=1,w=-1,v=0\); sia \(F_r=f(r),G_r=g(r)\). La condizione differenziale esatta \(Q_{Mr}|U=\Omega_{Mr}|U=0\) dà
\[
 F_r-G_r=2\delta\kappa,\qquad F_rG_r=1+2\kappa.
\]
Inoltre \(\operatorname{tr}(r^2)=H_P(r,r)=2\), quindi gli autovalori del blocco r su Mat₂ sono ±1. Il pairing fisico \(\beta_{P+t r}|D^2\) ha rank5 per t≠±1, con gli stessi radicali Y sinistro e X destro; a t=±1 ha rank3. Il centro Q-only ha \(g_5(r)=0\): nell'ordine \(T(r,y_0,x_0)=0\), r∈K∩L spegne le due gambe ordinarie, le P-only non vedono la reverse perché a(y₀)=b(x₀)=0, e raw ha v(r)=0 con i due assi puri f,g.

## Non può esserci calo del pairing raw sotto 3 lontano dai due poli

La bilineare raw sulla slice \(P+t r\) ha riga g e colonna f identicamente zero (coordinate ambiente ristrette a U). La riga f è \((1+t G_r)v\), la colonna g è \((1+t F_r)v\), perché le triplette non usano f,g e la binaria ha \(v(r)=0\). Quindi se \(F_r\) o \(G_r\) è nonzero, a t uguale al suo reciproco negativo la raw ha rank≤2 (restano al più due righe o colonne centrali).

Per t≠±1, le righe \(\beta_{P+tr}(K,.)\) e colonne \(\beta_{P+tr}(.,L)\) hanno rank2 e sono puramente raw (r∈K∩L non serve a questo passo, bensì l'indipendenza dei rispettivi kernel). Se questa raw avesse rank≤2, esaurirebbero i suoi supporti, quindi niente righe Y o colonne X. Anche la slice ordinaria ha perciò i supporti fisici, cosicché i Q-active sono entrambi nulli sulla slice (indipendenza globale). Per rango fisico5 e rank raw≤2, tutti e soli i tre P-only sono attivi, e tutte le loro b annullano X e a annullano Y. Nelle slice **P base** su X² e Y² le ordinarie sono allora zero anche se lo slot Q misto è attivo (gambe reverse). Dunque H_P|X²=H_P|Y²=0 e F raw su entrambe le ali è zero. L'argomento C834 forza \(M(X)=M(Y)=\langle e_f,e_g\rangle\), ma l'intersezione alare è una sola retta per C843. Contraddizione.

Quindi \(F_r,G_r\in\{0,1,-1\}\). Poiché \(\delta^2=-3\), sostituendo nelle due condizioni iniziali l'unica possibilità è
\[
 F_r=G_r=\varepsilon\in\{1,-1\},\qquad \kappa=0 .
\]

## Pickoff esatto al polo opposto

Ora su U vale w=−u. Le tre gambe della tripletta sono −v/2, \(\delta u-v/2\), \(-\delta u-v/2\). Il contributo a \(\beta_r\) della tripla è \(-u\otimes v-v\otimes u\) (somma ciclica pesata 2/3); quello della binaria è \(\varepsilon(f\otimes v+v\otimes g)\). Ne segue sulla slice \(P-\varepsilon r\):
\[
 H_{P-\varepsilon r}=2(u+\varepsilon v/2)^2
                  =\tfrac12 \operatorname{tr}(r\,\cdot)^2 .
\]
Sottraendo al vero pairing, resta esattamente il rango2 del blocco fisico offdiagonale interno e una dyade tra X e Y sulla linea eigen −ε. Le famiglie ordinarie sono indipendenti, quindi **esattamente due P-only attivi** e **zero Q-active** sulla slice \(P-\varepsilon r\); i due supporti sono esattamente le due 2D ali fisiche citate. In particolare il terzo P-only e il Q misto devono annullarsi alla stessa slice. Questo isola un pencil di due prodotti su due direzioni, ma non chiude ancora la carta. Restano anche J=2 e W=5.
