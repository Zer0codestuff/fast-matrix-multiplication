# C858 · W5/J0 a grafico: entrambe le maschere di due posti, normali attive sulle ali

Contesto: W=5, J=0, due ali iniettive, \(D_0\cap(X+Y)=0\). C834 dà x₀ pura f in X e y₀ pura g in Y, con \(b_i(x_0)=a_i(y_0)=0\) per i tre P-only. Il kernel raw ha dim2; le sue righe/colonne esauriscono le intersezioni del supporto ordinario con l'annullatore di X/Y (rank3 meno proiezione1). Come C835, nessuna pura Y* fra le righe o pura X* fra le colonne, da cui b_i|V indipendenti (V=R+X) e a_i|V indipendenti da C825. Non si presume invece che b_i|R siano tutte una base.

## Maschere trasferite

Sul momento \(T(x_0,x_0,z)=0\), il supporto P nelle b è disgiunto dall'intera famiglia Q delle due a pure Y; così \(g_i(x_0)=0\) sul supporto \(\alpha_i=a_i(x_0)\), e **ogni** centro Q con \(b_Q(x_0)\ne0\) è zero. I passi di C836/C838 si trasferiscono: se α=0, v|V=0 e \(T(x_0,V,V)=0\) spegne tutti i centri P in x₀; il forward cadrebbe a rank1. Dunque α nonvuota. L'identità su V² impone un solo \(\gamma_j=g_j(x_0)\ne0\) fuori maschera, con \(|I|=1\) o2, 
\[
 a_j=\sum_{i\in I}c_i b_i,\quad g_i-g=-\gamma_j c_i b_j/\alpha_i\quad(i\in I).
\]
Il \(b_j|R\) è la normale al Borel x₀, e \(g|R\) ne dà l'autovalore. Tutto sopra ℂ sino a qui.

## Maschera uno esclusa, anche senza una base b su R

Se α₁=1 sola, scrivi j=2 e \(b_1|V=-f_0 v,\ a_2|V=c b_1,\ c\ne0\). Su \(V_0=\ker v|V\) ricorrono le identiche equazioni da una sola ordinaria di C842. I primi tre passi di C842 si trasferiscono:
- v annulla X (altrimenti Gram3 impossibile per skew e rank1).
- Gram su V₀ rank1, e u,w indipendenti: se le due Fourier annullassero X come nell'altra possibilità di C842, allora M(X)=span(e_f,e_g) e incontrerebbe M(Y) in e_g, contro grafico, anche se qui U contiene e_g.
- Quindi \(G=-2(w+\lambda u)^2/\lambda\) su V₀ e \(g_3\parallel w-\lambda u\), \(\lambda^3=-1\).

Ora \(N_v\) duale nilpotente di v|R ha linea kernel/immagine \(X_v\). Su V₀ i radicali fisici N_v e X hanno \(v=0,w=-\lambda u\); su X vi è una direzione con u nonzero (altrimenti entrambe le ali condividerebbero e_g). Si può quindi scegliere \(x\in X\) tale che \(d'=N_v+x\) sia raw **puro g** (eventualmente zero), compensando u,w lungo l'ala visibile e f lungo x₀. Non si afferma che d' sia raw spento. Il suo raw pairing a sinistra è zero, a destra è \(g(d')v\). In riga su V, \(S_P(d',\cdot)=\operatorname{tr}(N_v\cdot)\propto b_1\), quindi solo \(a_1(d')\ne0\). In colonna su V, \(S_P(\cdot,d')=\operatorname{tr}(N_v\cdot)-g(d')v\propto a_2\), quindi solo b₂(d') può essere nonzero. Inoltre \(g_3(d')=0\) perché u,w entrambi zero su d'.

Se \(X_v\ne\mathbb C x_0\), prendi h con autovalori +1 su x₀ e −1 su X_v. Se sono la stessa retta, scegli comunque h con +1 su x₀ e −1 su un complemento. In entrambi i casi \(b_1(h)=b_2(h)=0,\ g_1(h)=1\). Nel forward \(T(h,d',y)\) la raw pura g in d' darebbe solo \(f(y)v(h)g(d')=0\) e le Q-active muoiono. L'unico termine P è \(a_1(d') b_1(y)=yx\) dalla riga P. Ma la fisica è \(y h x\), quindi **x∥x₀**. Di qui \(b_1|Y\parallel(y\mapsto yx_0)\) e, dalla riga P di x₀, anche \(v|Y\) sulla stessa retta. Inoltre \(b_2(d') a_2|Y=-g(d')v|Y\) dalla colonna P.

Se le due linee sono distinte, il forward \(T(N_v,x_0,y)=yN_v x_0\) può contenere soltanto \(f_0 g(N_v)v(y)\), \(b_1(y)g_1(N_v)\), e \(\gamma_2 b_2(N_v)a_2(y)\); raw N_v pura f/g e x₀ pura f. Se b₂(d')≠0 anche a₂|Y è proporzionale a v|Y. Se b₂(d')=0 allora b₂(N_v)=0 perché x∥x₀. In tutti i casi avresti soltanto la direzione yx₀, mentre il fisico è una forma nonzero lungo X_v, assurdo.

Se le due linee coincidono, b₂(N_v)=0 per Borel, quindi b₂(d')=0. La colonna su V forza g(d')≠0 (il coefficiente fisico \(\operatorname{tr}(N_v\cdot)\) è nonzero), e la colonna su Y forza v|Y=0. Prendi x₁∈X con a₁(x₁)=0 e x₁ indipendente da x₀. Nel forward \(T(N_v,x_1,y)\) raw morto (v su X,Y e N_v è zero nelle rotazioni con N_v puro f/g); le P-only muoiono perché \(b_i(N_v)=0\) per ogni i, \(a_3(N_v)=g_3(N_v)=0\), \(b_1(x_1)=0,\ a_2(x_1)=0\), \(N_v\) nel Borel b₂. La fisica \(y N_vx_1\) è nonzero. Contraddizione.

Quindi la maschera su x₀ ha **esattamente due posti**, e per dualità anche su y₀.

## Ciascuna normale del centro visibile deve vedere la sua ala

Normalizza \(\alpha_1=\alpha_2=1\), \(\beta=b_3|V\) centro visibile. Su \(V_0=\ker\beta\) vale \(F+3g(G-h)=0\). Supponi \(\beta|X=0\), quindi G fisico \(=2h_B^2\) con \(g|R_B=h_B\). Se \(\dim M(V_0)=4\), il cubico impone che un fattore \(L_0=u+w-v/2\) della tripla sia \(k g\) su \(W_0=M(V_0)\), dopo fase. Se k=0, sul piano raw \(u+w=v/2\) l'identità \(G=H_\mathrm{diag}-fv\) dà \(G=(u-w)^2/2+3v^2/8+gv\), rango3, no. Se k≠0, coordinatizza W₀ con u,w,v,f; sostituisci \(g=(u+w-v/2)/k\) in \(G=H_\mathrm{diag}-fv-2k L_1L_2/3\). Il coefficiente di \((u-w)^2\) è \((1-k)/2\), senza misti con \(u+w,v\). Per rango1, k≠1 costringerebbe il rimanente blocco zero: coefficiente \((u+w)^2=-(3+k)/6\) darebbe k=−3, ma il misto \((u+w)v\) è \(1/k-k/3\ne0\). Dunque k=1 e \(G=-2g^2/3\), contro \(2h_B^2\) e \(g=h_B\) sul Borel interno. Pertanto \(\dim W_0\le3\).

Allora trasferiscono C840 e finale C841: h_B raw e X iniettivo danno dim W₀=3; il dark su V₀ proietta N_B e induce \(a_1-a_2\parallel b_3\), \(H|W_0=2h_B^2+f_0 a_1\otimes v\). W₀ non contiene e_g perché la colonna di e_g sarebbe v ma da tale formula sarebbe \(2h_B(e_g)h_B\), incompatibile con v(e_g)=0 e v|W₀≠0. Si applicano quindi lo stesso piano (s,t,B) e \(g|X=Bv\ne0\). Nell'ordine contrario \(T(x_1,x_0,z)=0\), il termine Q ora può usare entrambi i Q-only, ma il centro \(g_Q(x_0)\) è zero sui posti con \(\beta_Q(x_0)\ne0\). I rimanenti sono disgiunti dal supporto Q della pura \(\beta_P(x_0,\cdot)\), perciò l'equazione forza ugualmente g(x₁)=0, assurdo. Quindi **\(\beta|X\ne0\)**. Duale: la normale del centro Y ha \(\alpha|Y\ne0\).

**Residuo:** W5/J0 grafico con due maschere di due posti, due normali attive sulla rispettiva ala, più le altre classi W5. Nessuna chiusura dell'intera firma.
