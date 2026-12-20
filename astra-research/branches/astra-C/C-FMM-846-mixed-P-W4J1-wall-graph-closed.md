# C846 · Chiusura integrale delle pareti W4/J1 col kernel a grafico

Contesto C844/C845. Entrambi i radicali ambiente nell'iperpiano W4, una Q-active mista, grafico raw, U parete esatta con un fattore della tripla spento. C845 ha escluso centro visibile comune. Qui i due centri visibili P sono distinti \(j\) sul puro f x₀ e \(k\) sul puro g y₀. Sia \(i\) il terzo slot; l'intersezione delle due maschere di cardinalità due è precisamente i. Gli assi Q-only x₀,y₀ sono accoppiati \(y_0x_0\ne0\). In una base fisica che li mette su e₁ e e₁*, \(b_j|R\) è multiplo di \(r_{21}\), \(a_k|R\) di \(r_{12}\).

## Due accoppiamenti possibili, uno espulso dal vettore dark

C845 e duale danno \(a_j\) proporzionale a una sola b attiva \(b_p\), \(p\in\{i,k\}\), e \(b_k\) a una sola a attiva \(a_q\), \(q\in\{i,j\}\), sulle rispettive V=R+X e \(V'=R+Y\). Se p=k allora q=j, e viceversa, per indipendenza delle basi interne. Restano quindi le coppie (k,j) o (i,i).

Con p=k, \(b_p(y_0)=0\) per definizione della maschera duale. Il dark d₀ di C845 ha interno \(r_0\ne0\) nilpotente trace-duale di \(a_j|R\), e il suo momento \(T(d_0,x_0,y_0)\) impone \(y_0 r_0x_0=0\). Per nilpotenza, con \(r_{0,11}=0\) uno solo dei due fuori diagonale è nonzero. Se \(r_0\parallel E_{21}\), allora \(a_j|R\parallel r_{12}\parallel a_k|R\), contro indipendenza (j≠k). Se \(r_0\parallel E_{12}\), allora \(a_j|R\parallel r_{21}\parallel b_j|R\), ma nel caso p=k valeva \(a_j\parallel b_k\), ancora contro indipendenza. Dunque p=q=i.

## Le due identità cubiche richiedono due basi proporzionali

Oltre all'accoppiamento, le stesse equazioni di C845 danno **l'identità completa per il centro inattivo** sul lato x₀. Infatti, con il solo coefficiente \(c_p\ne0\), \(r=0,\ s=c_1-c_2,\ c=c_2\), le coordinate di C845 rendono
\[
 b_1 A+b_2 B=c_p\beta b_p .
\]
Sostituendo nella cubica e dividendo per il polinomio nonzero \(c_p\beta b_p\), si ricava \(C-\gamma A_p+g=0\). Per definizione \(C=g_j-\gamma f,\ A_p=a_p-f\) (normalizzo f(x₀)=1 e \(a_p(x_0)=1\)), quindi
\[
 g_j+g=\gamma a_p\quad\text{su V}.
\]
Vale la duale su V′: dopo normalizzare g(y₀)=1 e le a duali attive (le b originali), \(g_k+f\) è un multiplo nonzero di \(b_q\). Il solo coefficiente di accoppiamento viene dal posto i, perciò l'altro attivo sul primo lato, k, soddisfa \(g_k=g\) su V dalle formule C838. Dualmente l'altro attivo j soddisfa \(g_j=f\) su V′. Restringendo su R:
\[
 f+g=\gamma\,a_i=\text{costante nonzero}\cdot b_i.
\]
Ma a_i è proporzionale a b_k su R per l'accoppiamento duale q=i, mentre b_i e b_k sono indipendenti (i≠k). Contraddizione.

**Conclusione:** in W4/J1 **nessun kernel raw a grafico** è possibile, con uno o due radicali ambiente. L'unico residuo W4/J1 ha due radicali, una fase speciale C843, \(K\cap L\) retta semisemplice e \(D_0\cap(X+Y)\) retta. Restano anche J=2 e W=5. Nessun rank22 globale.
