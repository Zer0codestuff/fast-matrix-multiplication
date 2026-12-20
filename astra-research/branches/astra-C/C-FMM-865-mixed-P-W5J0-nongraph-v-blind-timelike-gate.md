# C865 · W5/J0 non grafico reale, v cieco sulle ali: resta una sola retta interna

Contesto C860/C862: intersezione raw alare esattamente una retta, con generatore z₁=M(x₁)=M(y₁) reale e con componente centrata nonzero. x₀,y₀ sono puramente f,g. Scrivo H per il pairing raw C825 e G per la forma fisica di traccia su R=sl₂, di firma (2,1). Considero esattamente \(v|X+Y=0\), non gli altri rami.

## Le due uniche rette in ker v sono strettamente negative

C862 dà v attivo sia su K sia su L. Prendo \(k\ne0\) sulla retta \(K\cap\ker v\). Se u(k)=0, anche w(k)=0, quindi \(\beta_P(k,\cdot)=H(k,\cdot)=f(k)v\). La riga fisica nonzero dà f(k)≠0. Il supporto di v su Y è zero, quindi \(k_X=0\). Ne segue che v è puramente interna, con duale di traccia proporzionale a k. Poiché v(k)=0, k∈sl₂ è nilpotente. Il piano \(k^\perp\subset R\) ha Gram nonnegativo: in base reale k=E₁₂ è il Borel triangolare, con quadratica \(2a^2\); il suo radicale è precisamente Rk.

Prendo ora \(l\ne0\) sulla retta \(L\cap\ker v\). Il suo raggio interno sta in \(k^\perp\); poiché \(l\in R+Y\), \(\beta_P(l,l)=G(l_R,l_R)\ge0\). Ma \(H(l,l)=-2|u(l)|^2\le0\), e coincidono perché l∈L. Dunque u(l)=w(l)=0, \(l_R\in\mathbb Rk\), e \(\beta_P(\cdot,l)=H(\cdot,l)=g(l)v\) forza \(l_Y=0\) usando il supporto di v su X. Ciò darebbe \(K\cap L\ne0\), vietato da C861 per W5. Per dualità anche u(l) nonzero. In particolare entrambe le rette in ker v hanno Gram strettamente negativo.

## La sola retta interna e la proiezione dell'altra

C862: dopo dualità, \(a_P|R\) ha rango2, quindi \(K\cap R=\mathbb R r\ne0\). Siccome \(v(r)=H(r,y_0)=0\), è proprio la retta precedente. Sia \(l\) un generatore di \(L\cap\ker v\). Si ha \(H(r,z_1)=0\) dal margine su X, \(H(z_1,l)=0\) dal margine su Y, e \(u_1=u(z_1)\ne0\) perché v(z₁)=0 e la proiezione centrata è nonzero. Come w è il coniugato di u,
\[
 \Re(\omega u(r)\overline{u_1})=0,\qquad
 \Re(\omega u_1\overline{u(l)})=0 .
\]
Le fasi di u(r)/u₁ e u(l)/u₁ sono quindi −π/6 e +π/6 modulo π. Ne segue
\[
 G(r,r)=-2|u(r)|^2,\quad G(l_R,l_R)=-2|u(l)|^2,\quad
 |G(r,l_R)|=|H(r,l)|=2|u(r)u(l)|.
\]
Nel termine incrociato uso r interno e r∈K; tale firma (2,1) non ammette un piano degenere contenente una direzione strettamente negativa, quindi \(l_R\parallel r\). Normalizzo \(l=r+y\) con \(y\in Y\). Dato C861, y≠0. Se \(L\cap R\ne0\), dall'analogo \(v(l')=H(x_0,l')=0\) tale retta sarebbe proprio Rl, contro y≠0. Dunque **b_P|R ha rango3** e l'unica famiglia che perde rango è a_P|R.

Il margine in x₀ dà \(y x_0=0\). Siccome \(u(l)-u(r)=u_1\chi(y)\), con χ(y) reale, le parti immaginarie dei rapporti sono uguali; le norme sono uguali dalla normalizzazione \(l_R=r\). Si ottiene esattamente
\[
 u(r)/u_1=t e^{-i\pi/6},\qquad u(l)/u_1=-t e^{i\pi/6},
 \quad\chi(y)=-\sqrt3 t\ne0,\quad t\in\mathbb R^\times.
\]
Infine la cubica sul r comune alla slice interna v=0 dà Re(u(r)³)=0, quindi \(u_1^3\in\mathbb R^\times\). Una fase ciclica permette allora u₁=w₁ reale nonzero. Questo è un vincolo sul raw della frontiera, non soltanto un conto di rango. Rimane il caso con esattamente una famiglia interna full rank, oltre a v attivo sulle ali. Nessuna chiusura del rank22 globale.
