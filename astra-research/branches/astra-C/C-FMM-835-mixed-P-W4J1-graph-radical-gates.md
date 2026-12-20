# C835 · Rank3 unilaterale W4/J1: grafico interno, supporti proibiti, primi centri nulli

Contesto C834, due ali iniettive, \(\dim M(D)=4\), una sola delle due Q-active anche P-attiva. Siano \(\alpha_4\in Y^*,\beta_4\in X^*\) le due gambe del misto; \(\alpha_5,\beta_5\) le gambe dello slot Q-only. Riscalo ponendo \(S_Q=\alpha_4\beta_4+\alpha_5\beta_5\), quindi le basi sono biortogonali per il pairing fisico. Indico \(x_0\in\ker\beta_4\cap X\), \(y_0\in\ker\alpha_4\cap Y\), nonzero. Allora \(y_0x_0\ne0\). Per C834, le b P-only ristrette a X sono proporzionali a \(\beta_4\) perché il rango esterno è esattamente uno e contiene quello slot; dualmente per a su Y. Quindi \(M(x_0),M(y_0)\) sono i radicali destro/sinistro di H ristretto.

Considero qui la carta in cui l'iperpiano raw \(U=\ker\ell\) **contiene esattamente uno** dei due radicali ambientali e_f,e_g. Per dualità prendi \(\ell_f=0,\ell_g\ne0\). Allora M(x₀) è puro f; M(y₀) non è il radicale ambiente sinistro, e \(H_E(M(y_0),\cdot)\propto\ell\) nonzero. Il suo coefficiente lungo g è v(y₀), dunque \(v(y_0)\ne0\). In particolare il forward pairing correttivo \(H_P(x_0,y_0)=f(x_0)v(y_0)\ne0\) e quello reverse è zero esatto.

## Il kernel raw è un grafico su R, con due supporti puri proibiti

Con \(\ell_f+\ell_g\ne0\), l'iperpiano U non contiene e=(0,0,0,1,1), radicale della skew ambiente; quindi \(\Omega|U\) è nondegenere. Questo esclude \(K\cap L\ne0\): una retta comune sarebbe interna (V∩V_duale=R), e H dai due margini vi è la stessa riga fisica. La sua contrazione skew è zero, quindi il raw è zero, poi il margine fisico è zero, contraddizione.

Per W=4, M(X) è esattamente l'annullatore destro di H(MK,.), e M(Y) esattamente l'annullatore sinistro di H(.,ML). Le due famiglie covarianti, viste su D via M*, intersecano soltanto il duale di \(K\cap L\) (la forma comune è puramente interna, per supporti fisici R*+Y* e R*+X*, e i suoi due preimmagini sono lo stesso r∈R). Quindi le due ali raw sono disgiunte. Pertanto \(D_0=\ker M\) proietta isomorficamente su R.

Le righe \(S_P(D_0,.)\) sono tre indipendenti e coincidono con \(\beta_P(D_0,.)\); annullano X. Sono esattamente l'intersezione \(\operatorname{row}(S_P)\cap\operatorname{ann}(X)\) perché la slice ha rango 4 con proiezione X di rango1. In quell'intersezione **non c'è alcuna covariante pura Y***: se \(\beta_P(d,.)\) è pura Y*, allora d_R=0, ma \(D_0\cap(X+Y)=0\). Dualmente nessuna pura X* nella colonna S_P che annulla Y. In particolare \(\alpha_5\notin\operatorname{span}(b_i\ \text{P-only})\), e \(\beta_5\notin\operatorname{span}(a_i\ \text{P-only})\). Inoltre \(v\notin\operatorname{span}(b_i)\): dalla riga x₀, \(S_P(x_0,.)=\beta_P(x_0,.)-f(x_0)v\), e \(\beta_P(x_0,.)\propto\alpha_5\) pura.

## Conseguenza sui centri

Poiché x₀ è puro f, raw \(T(x_0,x_0,\cdot)\) è zero (e il fisico è zero). Le sole ordinarie visibili sono
\[
  \sum_{i=1}^3 a_i(x_0)g_i(x_0)b_i+\beta_5(x_0)g_5(x_0)\alpha_5=0
\]
(delle Q rimane lo slot 5, l'altro ha \(\beta_4(x_0)=0\); le b P-only su x₀ muoiono). I due supporti del blocco precedente sono disgiunti, quindi \(g_5(x_0)=0\) e \(g_i(x_0)=0\) per ogni \(a_i(x_0)\ne0\). Non si assume che il supporto di a_i(x₀) sia nonvuoto.

Gate utile per la prossima eliminazione; non una chiusura W4/J1. Se U contiene entrambi i radicali, oppure J≠1, questi argomenti di supporto vanno adattati.
