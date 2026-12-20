# C842 · W4/J1: chiusa ogni carta con un solo radicale ambiente nell'iperpiano

Contesto C835–C841. W=4, J=1 (un solo slot Q-active anche P-attivo), esattamente un radicale ambiente contenuto nell'iperpiano U. Per dualità prendi x₀ pura f, \(U\) non contenente \(e_g\). C841 chiude maschera due; resta **maschera uno**. Rinomina \(a_1(x_0)=1\), \(a_2(x_0)=a_3(x_0)=0\) e l'unico centro visibile \(\gamma=g_2(x_0)\ne0\). Poni V=R+X e \(f_0=f(x_0)\). C835/C838 danno, su V:
\[
 b_1=-f_0v,\qquad a_2=c b_1,\qquad g_1=g-\gamma c b_2,\qquad c\ne0.
\]
Inoltre \(b_2|R\) è la normale al Borel fisico di x₀ e \(g(r)\) è il suo autovalore su quella retta; le b_i su V sono indipendenti e su R una base.

## Sottospazio speciale ker v: una sola ordinaria rimasta

Scrivi \(V_0=\ker(v|V)\). Su V₀ i due primi slot muoiono almeno in una gamba (b₁ e a₂), e le Q-active hanno a=0. Quindi la cubica e il bilineare diagonale fisico \(G(z)=\operatorname{tr}(z_R^2)\) su V₀ sono
\[
 2(u^3+w^3)+3 a_3 b_3 g_3=0,\qquad
 G=-2uw+a_3 b_3.
\]
In più la skew \(2\delta u\wedge w+a_3\wedge b_3\) è zero.

- Se v|X≠0, V₀ proietta su tutto R e G ha rango3. Ciò richiede u,w indipendenti, ma allora l'equazione skew forza \(\langle a_3,b_3\rangle=\langle u,w\rangle\), dando rango≤2. Quindi **v|X=0**.
- Se il Gram su \(V_0=(R\cap\ker v)+X\) avesse rango2, sia con u,w indipendenti (equazione skew) sia con u,w dipendenti (somma di due quadratiche simmetriche rank1), il supporto di H su V₀ starebbe nel supporto G, che annulla X. In entrambi i casi u,w annullerebbero X (nel caso dipendente rango H nonzero è necessario). Allora M(X) starebbe in \(\langle e_f,e_g\rangle\), impossibile per iniettività e \(e_g\notin U\). Quindi **G rank1**, cioè \(v|R\) è la normale nilpotente di un altro Borel. È distinto da quello di x₀: \(b_1|R\propto v|R\) è indipendente da \(b_2|R\).
- Ora u,w devono comunque essere indipendenti su V₀. Se dipendenti e F nonzero, \(F\) è un cubo puro, da cui a₃,b₃,g₃ sono tutti sulla stessa retta e G rank1 forza u,w interni, annullando X. Se F=0, quando H nonzero è un quadrato rank1 e l'altra dyade simmetrica non può avere supporto indipendente (darebbe G rank2); se H=0, anche cubica zero con u,w dipendenti impone u=w=0. In tutti i casi l'ala avrebbe solo f,g, escluso sopra.

## Il cubico binario determina esattamente il radicale fisico

Per u,w indipendenti, la fattorizzazione di \(u^3+w^3\) impone a₃,b₃,g₃ sulle tre direzioni semplici. Sia \(\lambda^3=-1\) la direzione rimanente \(g_3\parallel w-\lambda u\), e \(a_3b_3=T(w^2+\lambda u w+\lambda^2 u^2)\). La cancellazione skew impone \(T\lambda=\pm2\) perché le altre due radici differiscono di \(\pm\delta\lambda\). La scelta +2 dà G rank2 (det 4); la scelta −2 dà esattamente
\[
 G=-2(w+\lambda u)^2/\lambda.
\]
Quindi ogni radicale fisico di \(G|V_0\) ha \(w=-\lambda u\).

Sia \(N\) la normale duale nilpotente di v|R, a scala nonzero, con linea kernel/immagine \(X_v\ne\mathbb Cx_0\). \(N\) e tutta X sono nel radicale fisico su V₀; hanno v=0 e \(w=-\lambda u\). Nell'iperpiano U, il quoziente per e_f si mappa **iniettivamente** nelle tre coordinate (u,w,v) (poiché \(e_g\notin U\)). Ne segue che \(M(N)\in M(X)\): il piano M(X) contiene e_f e proietta sulla retta \(v=0,w=-\lambda u\) (non la può perdere per iniettività). Scegli \(d_0=N+x\), \(x\in X\), raw spento.

## Due frontiere fisiche incompatibili

Sulla riga e colonna di \(d_0\) ristrette a V, \(S_P=\beta_P\) sono il covettore puro interno \(\operatorname{tr}(N\cdot)\propto b_1\). Poiché b₁,b₂,b₃ e a₁,a₂,a₃ su V sono indipendenti e \(a_2=c b_1\), ne seguono **solo \(a_1(d_0)\ne0\)** e **solo \(b_2(d_0)\ne0\)** nelle rispettive famiglie. Inoltre \(g_3(d_0)=0\) perché \(g_3|V_0\parallel w-\lambda u\) e d₀ raw spento.

Scegli \(h\) traceless con autovalori +1 sulla retta x₀ e −1 sulla retta \(X_v\). Allora \(b_1(h)=b_2(h)=0\), \(a_2(h)=0\) e \(g_1(h)=g(h)=1\). Nel blocco positivo \(T(h,d_0,y)=y h x\) il raw è spento, le Q-active sono nulle (a,b annullano R, a annulla X, b annulla Y), e la sola ordinaria P rimasta è \(a_1(d_0)b_1(y)\): le due altre rotazioni muoiono per a₂(h)=0 e per \(b_1(h)=b_2(h)=g_3(d_0)=0\). Ma la slice P in riga d₀ dà esattamente \(a_1(d_0)b_1(y)=y x\). Quindi \(h x=x\), ossia \(x\in\mathbb C x_0\).

Ora la colonna d₀ della slice P su Y è zero fisicamente e per il raw. Dei Q-active solo il misto potrebbe entrare, ma \(\beta_4(d_0)=\beta_4(x)=0\); il Q-only ha g(P)=0. Quindi \(b_2(d_0)a_2(y)=0\), ossia **\(a_2|Y=0\)**. Inoltre la riga precedente mostra \(b_1|Y\parallel (y\mapsto yx_0)\), incluso zero.

Infine \(T(N,x_0,y)=yNx_0\) ha solo il contributo P \(g_1(N)b_1(y)\): Q-active ancora nulle nel verso positivo; raw nullo perché N e x₀ sono entrambi raw sulla stessa pura direzione f; nelle altre rotazioni b_i(x₀)=0 e \(g_2(x_0)a_2(y)=0\). Il risultato destro è multiplo di yx₀, ma \(Nx_0\) è nonzero sulla **diversa** retta \(X_v\). Contraddizione.

**Conclusione:** in W4/J1, U deve contenere ambedue i radicali ambientali e_f,e_g (per C834 non può contenerne nessuno se rank H=3). Rimangono questa carta a due radicali, J=2 e W=5. Non rank22 globale.
