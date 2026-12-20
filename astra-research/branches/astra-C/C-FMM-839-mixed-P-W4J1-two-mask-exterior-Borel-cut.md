# C839 · W4/J1, maschera due: il Borel dell'unico centro deve essere annullare tutta X

Contesto C838: un solo radicale ambiente nell'iperpiano W4, x₀ pura f, due α attive (slot 1,2), unico γ nello slot 3. Indico \(\beta=b_3|V\), ossia la normale precisa al Borel su R, con \(V=R+X\). Allora \(g_i-g\) per i=1,2 sono multipli di β su V. Poni \(V_0=\ker\beta\subset V\). Su V₀ i due centri attivi coincidono con g e il terzo slot ha b₃=0, quindi
\[
 F+3g(G-h)=0\quad\text{su }V_0,
\]
con G Gram fisico diagonale e h il raw di H_P. Qui g|V₀ è nonzero perché sul Borel interno g è l'autovalore nonzero di x₀.

## Supponi β|X≠0

V₀ proietta suriettivamente su R. Se contenesse un d nonzero raw spento, d_R≠0 (iniettività su X), quindi \(g\,\partial_d G=0\) impossibile per nondegenerazione e proiezione piena. Dunque M|V₀ iniettiva; V₀ ha dim4, così M(V₀)=U. Dalla cubica precedente, F su U è divisibile per g. Il termine binario \(3fvg\) è già divisibile, quindi uno dei tre fattori della tripla è multiplo di g, anche ammettendo un fattore a priori zero. Dopo una fase Fourier puoi porre
\[
 L_0=u+w-v/2=k g .
\]
Nell'ambiente 5D la covariante \(\ell=L_0-kg\) definisce l'iperpiano U (è nonzero per indipendenza delle cinque coordinate ambiente). Siccome proprio \(\ell_f=0,\ell_g\ne0\), k≠0.

Il radicale sinistro visibile y₀ ha v(y₀)≠0 (C835), quindi scala a v(y₀)=1. La riga ambiente \(H_E(y_0,\cdot)\) è \(-\ell/k\) confrontando il coefficiente lungo g. Si ottiene
\[
 w(y_0)=-\omega/(2k),\quad u(y_0)=-\omega^2/(2k),\quad
 f(y_0)=(1-k)/(2k),\quad g(y_0)=(1-k)/(2k^2).
\]
Il cubico fisico e tutte le ordinarie muoiono su y₀³: le a P-only annullano y₀, le b Q-active sono su X*, e il cubo puro Q è spento. Dunque F(y₀)=0. L'espansione dà \(F(y_0)=-(k-1)^3/(4k^3)\); perciò **k=1**.

## Difetto di rango del Gram

Con \(L_1=\omega u+\omega^2w-v/2,\ L_2=\omega^2u+\omega w-v/2\), si ha \(F=2 L_0L_1L_2+3 fvg\). Per k=1, dalla relazione fisica su V₀ segue l'identità
\[
 G=h-F/(3g)=-2uw+(u+w)v-\frac23 L_1L_2
   =-\frac23(u+w-v/2)^2=-\frac23 g^2.
\]
Quindi il Gram ha rango 1, contro il rango fisico 3 su V₀. Contraddizione.

**Conclusione:** nella carta precisa e con maschera di cardinalità due, \(\beta|X=0\). Allora V₀ è il Borel+X; il suo Gram è \(2r_{11}^2\), e ogni direzione raw spenta in V₀ deve proiettarsi sul nilpotente del Borel (dalla stessa derivata). Se nell'ulteriore sottocaso M(V₀)=U, l'argomento sopra si applica ancora e dà \(2r_{11}^2=-(2/3)g^2\), impossibile già su R_B dove g=r₁₁. Quindi **dim M(V₀)≤3**. Non ancora chiuso β|X=0 con tale immagine.
