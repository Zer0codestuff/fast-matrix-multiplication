# C844 · W4/J1 con due radicali ambiente: chiuso tutto il caso a grafico salvo tre pareti triple

Contesto C843. U 4D contiene e_f,e_g, H rank3 e una Q-active mista. x₀ pura f, y₀ pura g sugli assi fisici biortogonali dello slot Q-only, dunque \(y_0x_0\ne0\). **Si assume il kernel raw a grafico su R** (in particolare vale se \((\ell_u/\ell_w)^3\ne1\) per C843). Qui mostro che U deve essere esattamente il kernel di uno dei tre fattori della tripletta \(L_j=-v/2+\omega^j u+\omega^{-j}w\). Quindi l'intera regione fuori dalle tre fasi è esclusa.

## Due maschere, necessariamente due posti ciascuna

Le conseguenze C835–C838 si trasferiscono per entrambi i lati: grafico basta per pure forme Q proibite e basi ordinarie su R. Poni \(\alpha_i=a_i(x_0),\,\zeta_i=b_i(y_0)\), per i tre P-only. H_P(x₀,y₀)=0 per pure f e pura g; dalla slice P segue \(\sum\alpha_i\zeta_i=y_0x_0\ne0\). Le righe/colonne della stessa slice su R danno
\[
 f_0 v|R=-\sum_i\alpha_i b_i|R,\qquad
 g_0 v|R=-\sum_i\zeta_i a_i|R,
\]
con f₀,g₀ nonzero, \(a_i|R,b_i|R\) basi. Se la maschera α fosse un singolo posto i, il centro P unico γ sarebbe in j≠i e \(a_j|R\) sarebbe multiplo di \(b_i|R\), quindi di v|R. La seconda identità forza la maschera ζ concentrata **soltanto** su j, incompatibile con \(\alpha\cdot\zeta\ne0\). Analogo al contrario. Nessuna maschera piena per C838. Dunque entrambe hanno due posti.

## A meno di una parete, il Borel+X ha esattamente raw3

Normalizza α₁=α₂=1 e lo slot P con γ nonzero nel 3. Poni \(\beta=b_3|V\), \(V_0=\ker\beta\) su V=R+X. C838 dà \(\beta|R\) normale del Borel x₀ e \(g_i=g\bmod\beta\) per i=1,2. Vale quindi su V₀
\[
 F+3g(G-h)=0
\]
con G Gram fisico diagonale e h il raw di H_P; g nonzero. Se \(\beta|X\ne0\), come in C839, il Gram è nondegenere sulla proiezione R e l'identità forza M(V₀)=U. Se M(V₀)=U, F è divisibile per g su U, e sottraendo il cubico binario lo è il prodotto dei tre \(L_j\). Un L_j è quindi multiplo \(k g\) su U, anche se il fattore è zero. Poiché \(e_g\in U\) e tutti L_j valgono zero in e_g, mentre g(e_g)=1, otteniamo k=0. Allora \(U=\ker L_j\) è una delle esatte tre pareti affermate.

Fuori da queste pareti, \(\beta|X=0\), e M(V₀) ha dimensione esattamente3 (h_B=r₁₁ discende al raw tramite la derivata del cubico; annulla X e è nonzero, mentre X inietta come piano). I passi lineari C840 si trasferiscono: il kernel raw su V₀ proietta al nilpotente del Borel e la slice rende \(a_1-a_2\propto b_3\) su V, e
\[
 H_P|V_0^2=2 h_B\otimes h_B+ f_0 a_1\otimes v .
\]
In particolare v|V₀≠0, data l'indipendenza delle b su R. **W₀=M(V₀) non contiene e_g**: altrimenti \(H_P(\cdot,e_g)=v\) su W₀, ma dalla formula sarebbe \(2h_B(e_g)h_B\) perché v(e_g)=0. Questo costringerebbe v proporzionale a h_B e \(h_B(e_g)=0\), contraddizione. Di conseguenza W₀/e_f inietta nelle tre coordinate (u,w,v) esattamente come in C840, anche se U intero contiene e_g.

Tutto il calcolo del piano (s,t,B) di C840 vale quindi su W₀, e C841 si applica senza modifiche: obbliga g|X=Bv≠0, mentre il momento contrario T(x₁,x₀,z)=0 e la separazione \(\alpha_4,\alpha_5\) obbligano g(x₁)=0. Contraddizione.

**Residui W4/J1 a due radicali:** (a) il kernel non è a grafico, possibile solo nelle tre fasi \((\ell_u/\ell_w)^3=1\); (b) se invece è a grafico, U è una delle tre pareti esatte \(L_j=0\) (una tripletta perduta sul D ma non su F). Nessuna conclusione per J=2, W=5 o rank22 globale.
