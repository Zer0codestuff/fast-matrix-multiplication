# C853 · Rapporti uguali J2/W4 reali: un solo kernel può avere Gram di rango uno

Contesto C849/C850/C852, W4/J2 a grafico e due rapporti misti uguali a d, su R. Scrivo \(g=a u+b w+c v+e f\) sul raw con e≠0,1, e \(\mathscr T=B^{-1}B^t\) il cosquare. Entrambi v|K e v|L sono nonzero per C849 (margini saturi), e il Gram su ciascuno ha una direzione strettamente negativa.

Se il Gram on K ha rank1, la proiezione K→R è rank1 (nessun piano reale con Gram semidefinito negativo in firma (2,1)), per cui c'è \(x\in K\cap X\) nonzero. Necessariamente v(x)≠0: su ker v in K la norma è \(-2|u|^2<0\) per ogni vettore nonzero in quella retta; altrimenti lì tutte u,w,v zero e le raw del piano vanno ricontrollate. Più precisamente, se per \(k\in K\cap\ker v\) anche u=w=0, C825 mostra che u,v non sarebbero indipendenti su K, e tutti i raw sarebbero proporzionali a v (incompatibile con rank2), quindi impossibile. Su x fisico \(G(x,x)=0\), perciò x non appartiene a ker v.

La coniugazione di C852 per \(P-dQ\) manda x pura X in \(-x/d\); quindi \(\mathscr T M(x)=-M(x)/d\). Dalla formula \(v'=e v\) segue **e=−1/d**. Dualmente se il Gram on L ha rank1, \(e=-d\) usando il cosquare inverso e la direzione pura Y. Se entrambi rank1, d²=1; d=−1 imporrebbe e=1 già escluso, d=+1 entrambi i rapporti +1 di C850 impossibili sui reali. Dunque **almeno un kernel ha Gram indefinito di rango2**.

## Covariante aggiuntiva quando il solo K ha rango uno

Nel coordinamento esterno di C850, \(B^{-\mathsf t}v=e B^{-1}v\) esattamente (si legge dalla formula cosquare). Con \(B^{\#-1}=\begin{pmatrix}0&-I/d\\I&0\end{pmatrix}\), il Woodbury di C850 e e=−1/d danno
\[
 P G_R^{-1} v_R^{\mathsf t}=
 - (1-1/d)\,(v_Y^{\vee},0)
 \quad\text{in }X+Y\cong U,
\]
dove \(P=M|R\) e \(v_Y^\vee\in X\) è il duale del pairing esterno. Infatti la differenza \(B^{\#-\mathsf t}v-eB^{\#-1}v\) ha componenti \(((1-1/d^2)v_Y,0)\), e uguaglia \(-(1-e)P G_R^{-1}v_R^{\mathsf t}\). Qui d≠±1 per C850/C852 in questa carta reale. In particolare il duale interno di v ha raw nella sola ala X, e una componente del kernel raw in R+X è nota a scala senza risolvere le ordinarie. Dualmente per L rank1. Nessuna chiusura del caso entrambi indefiniti.
