# C833 · Chiusa l'ultima ala singolare mista grande P: entrambe le ali raw sono iniettive

Contesto misto tripla+binaria sul P grande, cubo puro Q, C825. C829–C832 hanno chiuso ogni ala singolare tranne Type II con immagine raw unilaterale U di dim3 e skew nonzero. Qui chiudo tutta questa carta, sopra ℂ. Per dualità vale anche sull'altra ala. Non è una chiusura dell'intera firma: rimangono le ali iniettive.

## Passi fisici trasferiti e copertura del cubico

Su \(V=R+X_{\rm fis}\), denota β la normale interna nilpotente di C732, e \(T=c b_3\) la coordinata nonraw, \(w_{\rm o}=a_1-a_2-T\) la seconda covariante skew. Qui α=(1,1,0) per l'asse spento e b₁=β,b₂=−β,a₃=cβ. Il confronto dei termini nonraw di C733 (non usa i due tipi raw) vale anche se \(F=0\) inizialmente, perché \(F/\beta\) è un quadratico raw eventualmente zero. Dà
\[
 F=-3\beta w_{\rm o}L,\quad
 G=H_P+(w_{\rm o}+T)\otimes\beta+\beta\otimes T,\quad
 \mathcal A_{\rm ord}=(w_{\rm o}+2T)\wedge\beta\wedge L .
\]
Qui \(L=g_{20}\) raw. Se F fosse zero, L=0 e l'alternante fisico sarebbe interamente raw, impossibile perché U* annulla un vettore d₀ con componente interna nonzero. Analogamente β,L indipendenti, e L è interna per l'argomento dei supporti C733. Non si presume invece che β,w_o,L siano indipendenti. La 3-forma fisica su R ha quadrato −2 det Gram.

Prendi \(y=M x\ne0\) dalla retta visibile di \(X_{\rm fis}\). Allora β(y)=L(y)=0; \(Q_y=(dF)_y/3\) annulla U. Sul piano \(S=\ker\beta\subset U\), il Gram H_P è la metrica fisica del Borel, rango1, e y ne è radicale. La normale β è interna per C732, e la sua proiezione ha Borel degenerate rank1; l'immagine di \(\ker\beta\) fisico è precisamente S.

## Se v(y)=0

Da F(y)=H_P(y,y)=0 discende u(y)=w(y)=0. Se v|U≠0, \(Q_y|U=0\) dà f(y)g(y)=0, quindi l'ala visibile usa solo f o solo g. Se f(y)=0, dalla slice P su \(X_{\rm fis}\times V\) segue \((a_1-a_2)|X_{\rm fis}=0\) e inoltre H_P su \(X_{\rm fis}\times Y_{\rm fis}\) è zero. Con a₃ nulla su X fisico, la slice P positiva avrebbe rango ≤1 invece di 2. Se f(y)≠0, la stessa slice \(X_{\rm fis}\times V\) forza v|V multipla nonzero di β. Il blocco finale di C830 per \(c_v\ne0\), a partire da g|X fisico=0, non usa dimensioni di M(S): il controllo all'asse x fa g₁−g e g₂−g multipli di b₃ e riduce il rango positivo in R a ≤2, impossibile. (Precisamente \(g_2=g+\nu b_3,\ g_1=g+(\nu+k)b_3\).) Se v|U=0, usa il blocco \(c_v=0\) di C830: da u,w,v morti su X fisico e v morto su V, i raw su ogni triplo (x,d,d') in V³ sono zero anche se entrambe f,g veggono x; un x₁ annullato dalle tre a P-only finisce spento per tutte le nove gambe P, e il blocco positivo ha rango ≤1 contro 2.

## Base del piano se v(y)≠0

Scala y a v(y)=1. Prendi z∈S con v(z)=0 e \(u(z)=1,w(z)=-1\); questa scala e fase sono possibili perché H(z,z)≠0 (y è l'unico radicale nel piano), e la cubica dà \(w(z)^3=-u(z)^3\). La fase \(u\mapsto \xi u,\ w\mapsto \xi^{-1}w,\xi^3=1\) non cambia le formule raw. Poni \(a=u(y), b=w(y), r=a-b,t=a+b,p=f(y)+g(y),q=f(y)-g(y)\). Dalle due valutazioni H(y,z)=H(z,y)=0 seguite dalla diagonale,
\[
 f_z=-r-\delta t,\quad g_z=-r+\delta t,\quad p=2ab-1/2,\quad H_{ZZ}=2.
\]
Le tre condizioni del cubico nullo su \(\langle y,z\rangle\) danno
\[
 r^2=(1+t)(1-3t),\quad t[\delta q+r(1-2t)]=0,
\]
e quando t=0 danno \(q^2=-1/3\). Sono identità del verificatore al Mac; non si scarta nessuna radice della famiglia.

### Terza direzione raw; entrambi i tipi di dipendenza dei fattori

Scegli un terzo vettore x modulo y,z con u(x)=v(x)=0, sottraendo multipli di y e z, e scrivi \(x=(0,W,0,F_x,G_x)\). Nelle coordinate x,y,z (β=X), al taglio Y=0, u=Z,w=WX−Z,v=0 e il cubico è 2(u³+w³). Quindi lì vale \(2W^3 X^3-6W^2 X^2 Z+6W X Z^2\). Non si presume che z annulli \(w_{m o}\).

**W≠0.** Scala W=1. In coord. X,Y,Z (β=X) si ha \(L=L_z Z+L_x X\) con \(L_z\ne0\), poiché β,L indipendenti e L(y)=0. Scrivi \(w_{\rm o}=\Omega(x,y)Y+\Omega(x,z)Z+\mu X\), da \(\Omega=\beta\wedge w_{\rm o}\), e \(\Omega(x,z)=-2\delta\). Sul sottospazio fisico generato dai vettori x,z,e_T con Y=0 il Gram determinante è \(-H_{ZZ}=-2\). La raw alt è zero su questa terna perché e_T raw spento; quella ordinaria ha valore ±2 L_z. Dunque \(L_z^2=1\). Ma il coefficiente \(XZ^2\) calcolato sopra è 6 e deve valere \(-3(-2\delta)L_z\), da cui \(L_z^2=1/\delta^2=-1/3\), contraddizione. **Questo stesso argomento copre il caso di fattori dipendenti:** essendo y radicale dello skew, Ω(x,z)≠0 forza W≠0; non serve un altro caso.
 
**W=0.** Adesso Ω(x,z)=0 e Ω(y,z)=0, quindi z è davvero il radicale skew, \(d=\Omega(x,y)=F_x-G_x\ne0\), e i fattori sono indipendenti. Inoltre \(Q_y(x)=0\) dà \(g(y)F_x+f(y)G_x=0\). Il cubico in (x,y,z) è
\[
 3 X Y[\,F_xG_x X+M Z\,], \qquad M=F_x g_z+G_x f_z\ne0.
\]
Si può sostituire x con x−(F_xG_x/M)z per ricondursi a \(KXYZ,\ K=3M\); d, \(H_{XY}+H_{YX}=F_x+G_x\), H_ZZ e l'alternante \(\tau=F_xg_z-G_x f_z\) non cambiano. I due vincoli fisici C739 danno \(M^2=d^2\) e \(d\tau=M(F_x+G_x)\). La seconda differenza è esattamente \(4F_xG_x r\). Se r=0, allora t=−1 o 1/3, e \(M=\delta t\,d\); \(-3t^2\ne1\). Quindi r≠0 e una delle due F_x,G_x è zero. Dualmente basta \(G_x=0\): allora g(y)=0 e \(g_z^2=1\). Se t=0, g(y)=0 chiederebbe q=p=−1, ma q²=−1/3. Se t≠0,
\[
 0=p-q=(2t-1)[(t+1)-r/\delta].
\]
La seconda alternativa forza t=−1,r=0 per l'equazione su r², escluso. Quindi t=1/2, \(r=\pm\delta/2\), \(g_z=-r+\delta/2\) vale 0 o δ, ancora non ha quadrato 1. L'altra gamba è lo stesso con u,w e f,g scambiati e la fase/simbolo δ coniugati. Contraddizione.

**Conclusione:** nessuna ala singolare. La precedente riduzione C764 per doppia tripla non si può copiare direttamente ora: H ambiente ha rank4 (radicali destro/sinistro diversi) e due Q-active possono anche essere P-attive; le carte a due ali iniettive sono ancora da trattare. Riproduzione delle identità in fmm_mixed_P_small_skew_exact.py e C-FMM-833-mixed-P-small-skew-exact.log.
