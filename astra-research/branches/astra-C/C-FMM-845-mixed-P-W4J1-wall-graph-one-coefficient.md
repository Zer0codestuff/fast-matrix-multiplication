# C845 · Parete tripla W4/J1 a grafico: un solo coefficiente di accoppiamento P

Contesto residuo C844: U 4D con entrambi i radicali, J=1, kernel raw grafico, e uno dei fattori della tripletta uguale a zero su D. Dopo fase \(\ell=u+w-v/2=0\) su U, sicché F=3fvg e il raw triplet D³ è zero. Le due maschere sono entrambe di cardinalità due. Sul lato X, x₀ pura f, normalizza f(x₀)=1 e \(\alpha_1=\alpha_2=1\), unico γ nello slot 3. Poni \(V=R+X,\ \beta=b_3|V,\ V_0=\ker\beta\) e \(a_3=c_1 b_1+c_2 b_2\) su V. C841 trasferisce la contraddizione se \(\beta|X=0,\ \dim M(V_0)\le3\), usando che M(V₀) non contiene e_g (C844). Se \(\beta|X\ne0\), la derivata del Gram fa M(V₀)=U. Quindi in ogni possibile residuo **M(V₀)=U**.

## Slice ordinaria sul Borel e direzione raw spenta

Su V₀ i due centri attivi sono g e b₃=0, così \(G=H_\mathrm{diag}-fv=2u^2-uv+v^2/2+gv\), di rango3 perché u,v,g sono indipendenti in U sulla parete. In particolare \(\beta|X\ne0\) (se no il Gram fisico era rank1). Con \(W=g-\delta u\), la slice ordinaria, non solo la diagonale, vale esattamente
\[
 S_P|V_0^2=-f\otimes v+\tfrac12(W\otimes v-v\otimes W).
\]
Prendi \(d_0\in\ker M|V\) e scala \(\beta(d_0)=1\); V si coordina con i quattro raw di V₀ e \(\beta\). Con parametri p,q,r,c,s e q≠0, matching delle due dyadi dà
\[
 b_1=pv+qW+r\beta,\quad b_2=(-1-p)v-qW-r\beta,
\]
\[
 a_1=f-W/2-(p+1)v/(2q)+(c+s)\beta,\quad
 a_2=f-W/2-pv/(2q)+c\beta .
\]
Poni \(\Delta=c_1-c_2\). La riga/colonna di d₀ devono coincidere in V² con la stessa riga fisica interna; usando \(a_3=\Delta b_1-c_2 v\) ciò impone \(s=\Delta,\ c=c_2+r/(2q)\). **\(\Delta\ne0\)**, perché se fosse zero allora \(a_3\propto v\) e la maschera opposta su \(b_i(y_0)\) sarebbe singleton (la colonna fisica P in y₀ su R è zero e H dà g(y₀)v, con le a_i basi su R).

## Identità cubica e riduzione finita

Scrivi \(A=a_1-f,\ B=a_2-f,\ C=g_3-\gamma f=l v+m W+n g+o\beta\) (C annulla x₀ puro f). Dalla cubica zero su V, i due centri attivi \(g_i=g-\gamma c_i b_3\) e v=−(b₁+b₂) danno
\[
 g(b_1 A+b_2 B)+\beta[c_1 b_1(C-\gamma A)+c_2 b_2(C-\gamma B)]=0.
\]
Il coefficiente gWβ impone n=−1; quello gvβ impone \(c=c_2-r/(2q)\), dunque **r=0**. Il coefficiente W²β impone \(m=-\gamma/2\). A questo punto, nella parte non-g del coefficiente di β rimane
\[
 v\big[c_1(l+\gamma(p+1)/(2q))\,b_1|V_0+
        c_2(l+\gamma p/(2q))\,b_2|V_0\big]=0.
\]
Poiché le due b su V₀ sono indipendenti e \(\gamma\ne0\), ne segue **\(c_1c_2=0\)**. Quindi a₃ è multipla di una singola b attiva b_p, \(p\in\{1,2\}\), con coefficiente \(c_p\ne0\). Questo si trasferisce anche dualmente (il centro visibile in y₀ è l'opposto).

Dati esatti al vettore d₀: \(a_p(d_0)=c_p\), ogni altra a P-only zero; \(b_3(d_0)=1\), le altre b zero. La proiezione r₀ è duale di \(a_3|R\), nonzero e nilpotente perché \(G(d_0,d_0)=S_P(d_0,d_0)=0\). Nel momento \(T(x_0,d_0,z)=0\) il raw è spento, le ordinarie P-only tutte zero, e rimane al più il Q-only, dunque **\(g_5(d_0)=0\)**. Nel momento positivo \(T(d_0,x_0,y_0)\), le Q si annullano perché \(g_5(x_0)=0\), e resta
\[
 y_0 r_0 x_0=-\gamma c_p\,b_p(y_0).
\]
In particolare, se il centro visibile sul lato y₀ è anch'esso lo slot 3, \(a_3|R\) è la normale al Borel di y₀ (C838 duale), quindi \(y_0 r_0=0\), mentre \(b_p(y_0)\ne0\) perché entrambe le maschere sono allora 1,2. **Il caso con lo stesso centro visibile nei due lati è chiuso.** Con i due centri diversi, queste identità non sono ancora una contraddizione.

Residuo W4/J1 a grafico e parete: due centri P visibili distinti, accoppiamento su un solo fattore per ala. Restano anche fase con kernel non grafico, J=2 e W5.
