# C857 · Chiusura di tutto W4/J2 su Q: l'ultimo doppio rank1 richiede parametri irrazionali

Contesto C833–C856, ripetizione mista sul P grande e Q cubo puro, J=2. Il non grafico cade su R in C851; nel grafico restava, dopo C855/C856, **soltanto** il doppio kernel reale di Gram negativo rango1, coi due rapporti misti distinti. Qui chiudo il residuo **sopra Q**, non sopra R. Il risultato rimane scoped alla firma ciclica; tutto W5 resta aperto.

## Razionalità effettiva dei parametri

La decomposizione ipotetica è su Q. Anche gli idempotenti P,Q della F2 split sono su Q: un elemento non scalare di F ha due autovalori con molteplicità fisiche diverse (2 e 1), quindi nel caratteristico razionale ciascuno è fisso sotto Galois; gli idempotenti sono i polinomi interpolanti razionali. Si possono quindi normalizzare tutte le gambe attive con scale razionali. Le forme raw f,g,v sono razionali, u,w coniugate in Q(ω); una fase ω^j mantiene u+w razionale. La relazione dell'iperpiano \(g=(x+\delta y)u+(x-\delta y)w+c v+e f\) ha \(e\in Q\) per unicità dopo normalizzare il coefficiente di g. Sul piano K dopo la fase, \(u=\gamma v+i h,\ w=\gamma v-i h\) con \(u+w=2\gamma v\), e \(v|K\ne0\) (C849 e grafico saturo); **γ∈Q** perché K e tutte le forme coinvolte in questo rapporto sono razionali. Non si presume che h o i coefficienti Fourier singoli siano razionali.

## Coppia di piani rank1 e compatibilità duale

Per ogni K reale rank1, usa le coordinate C855 \(A=\rho/(2\sqrt3)+2\gamma,\ B=(A-1)/(3A+1),\ A'=(A+1)/(1-3A)\), \(\gamma=(A-B)/4,\ \gamma'=(A'-A)/4\). Ora \(\theta=-2\gamma(2\gamma+1)\), \(\sigma=-(2\gamma+1)\rho/(2\sqrt3)\) (anche all'eccezione \(\gamma=1/4,\theta=-3/4\), verificata direttamente). Sia Z l'analogo A per il kernel **duale** L. In termini di \(A,e\), confronto di \(g=e f+(x+\delta y)u+(x-\delta y)w+c v\) sul piano iniziale e di \(u'=\omega^2u+\omega\bar\lambda v/2,v'=e v\) sul trasformato dà
\[
 y=-(B-eA)/2,\quad x=-4(e\gamma'-\gamma)-3y,\quad
 c=(2\gamma+1)(B+e A)/2-2x\gamma .
\]
Le due formule sui cubici nulli e il cosquare di C856 valgono anche per rango1. Con \(Z,1/e\) ricostruisci i tre dati duali. Essi devono coincidere con \( \omega^j(-x+\delta y)/e\) per la covariante Fourier e \(-c/e\) per l'altro coefficiente, per uno fra i tre \(j=0,1,2\). I denominatori \(3A\pm1,3Z\pm1,e\) sono nonzero per i due piani validi e B invertibile.

## Certificato saturo e scelta della retta pura

Sul piano K, la retta pura \(x_*\in K\cap X\) è il radicale fisico del Gram (proiezione su R rank1 negativa). Scala \(v(x_*)=1\), possibile perché la retta \(v=0\) in K ha norma strettamente negativa. Le cinque coordinate allora sono
\[
 (u,w,v,f,g)=\left( \frac{A-B+\delta(A+B)}4,
                    \frac{A-B-\delta(A+B)}4,\ 1,\
                    \frac{A(A+2B-1)}2,\ \frac{B(2A+B+1)}2\right).
\]
Il cosquare di C856 manda la pura x_* in una pura \(\tilde x_*\) che uccide tutte le b P-only, sommando le due rette assiali; se la pura trasformata fosse proporzionale a x_*, C854 la escluderebbe. Quindi \(M(X)=\langle x_*,\mathscr T x_*\rangle\). Dualmente \(M(Y)=\langle y_*,\mathscr T^{-1}y_*\rangle\) a partire da Z e dalla fase j. Nel grafico le due ali raw sono complementari, quindi le quattro colonne hanno **determinante nonzero**.

Il verificatore usa quattro coordinate u,w,v,f (g è la relazione), e sottrae multipli della colonna v=1 per ridurre quel determinante a 3×3 con coordinate razionali \((u+w)/2,(u-w)/(2\delta),f\). Integra le tre equazioni di compatibilità sopra con le due saturazioni (denominatori nonzero, numeratore del determinante nonzero) e riconta appartenenze ideali esatte su Q. Non è un conteggio a virgola mobile. Gli output necessari sono:
- j=0 o j=2: \(3A^2-1=0,\ e=3A-2,\ Z=-A\). Già e irrazionale.
- j=1: \((9A^2-5)(3A^2-3A-2)(3A^2+3A-2)=0\), e
  \(16e=-81A^5+81A^4+207A^3-189A^2-90A+64\).
  Sui due ultimi fattori, e riduce rispettivamente a \(5/2-3A/2\) e \(1-3A/2\): irrazionale perché discriminante 33. Se \(9A^2-5=0\), e=-1 ma \(\gamma=(3A-1)/6\), irrazionale, contro la razionalità di γ su K.

**Conclusione:** nessuna carta W4/J2 sopravvive su Q. Con C834 (J0) e C848 (J1), il misto grande P della firma p7/F2 split con due eccezioni miste e cubo singleton **richiede W=5 sopra Q**. Restano tutte le classi a W5 non escluse; non è un lower bound rank22 globale né una chiusura dell'intera firma. File fmm_mixed_P_J2_dual_rank1_rational_cert.py, C-FMM-857-mixed-P-J2-dual-rank1-rational-cert.log.
