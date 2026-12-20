# C873 · J2 non grafico: entrambe le cubiche di kernel in quattro carte lineari + due eccezioni

Contesto C867/C872. Pongo m=(U,T) come C872 e \(C_m=[[-2,6],[-6,-6]], J_m=C_m^{-1}\). I kernel sono esattamente K=\(B^{-t}\operatorname{span}(m,v,g)\cap(R+X)\), L=\(B^{-1}\operatorname{span}(m,v,f)\cap(R+Y)\). Le centrate su E identificano ann(d₀) con ambo le proiezioni X*,Y* suriettive (d₀ ha entrambe le componenti nonzero). Esiste quindi una unica retta di covettori centrati \(h_K\) che annulla X, una unica \(h_L\) che annulla Y. Si ha
\[
       K=\operatorname{span}(r,k),\quad k=B^{-t}h_K,\qquad
       L=\operatorname{span}(s,l),\quad l=B^{-1}h_L ,
\]
con r,s di C872, v(r)=v(s)=1 e v(k)=v(l)=0.

Nessuno dei due h_K,h_L è proporzionale a v. Infatti, se h_K=v normalizzato, la compressione e la simmetria delle coppie con v (C872) darebbero raw di k puro e_f+e_g: u=w=v=0, f=g=1. Allora il derivato direzionale della cubica F lungo r è \(3Q_{Mk}(Mr)=3v(r)=3\), impossibile poiché F|K=0. Dualmente h_L. In particolare **v_E vede entrambe le ali**. Inoltre \(m(k),m(l)\ne0\) per invertibilità di J_m, e la cubica in v=0 impone \(U(U-3T)(U+3T)=0\) su ciascuna retta. Vi sono esattamente tre fasi reali razionali possibili, trasportate dalla rotazione Fourier; si può normalizzare k a m(k)=(0,1), e trattare l nel suo frame Fourier di fase con m(l)=(0,−1). Le due normalizzazioni sono indipendenti solo come coordinate delle equazioni: la fase relativa rimane una scelta di 3, non si pone simultaneamente zero in un frame comune.

## Paragrafo K (m(k)=(0,1))

Se \(h_K=\gamma^t m+\nu v\), da \(m(k)^t=\gamma^t J_m\) segue \(\gamma=(-6,-6)^t\). Scrivo \(m(r)=(B_0,C_0)^t=-J_m^t b\), \(\mathfrak f=f(r),\mathfrak g=g(r)\). Poiché \(f(k)=\nu\), e il pairing con g si ottiene dal suo ordine inverso tramite la skew esterna,
\[
 g(k)=\nu+\gamma^t(J_m-J_m^t)b=\nu-12B_0.
\]
Sul piano K, per z=\(\lambda k+t r\), si ha \(v=t,\ U=tB_0,\ T=\lambda+t C_0,\ f=\lambda\nu+t\mathfrak f,\ g=\lambda(\nu-12B_0)+t\mathfrak g\).

## Paragrafo L (m(l)=(0,−1), nel frame della sua fase)

Dualmente \(h_L=\gamma^t m+\nu v\), \(\gamma=(-6,6)^t\). Scrivo \(m(s)=(B_0,C_0)^t=-J_m a\) in questo frame. Si ha g(l)=ν e \(f(l)=\nu+a^t(J_m-J_m^t)\gamma=\nu-12B_0\). Su L si usa lo stesso modello con T=\(-\lambda+t C_0\), e si scambiano \(\mathfrak f,\mathfrak g\) nell'ordine dei fattori: \(\mathfrak f=g(s),\mathfrak g=f(s)\).

## Soluzioni esatte del cubico binario, per ciascuna fase e ciascun lato

Poni \(\epsilon=+1\) su K, \(-1\) su L e sostituisci nelle tre componenti \(\lambda^2t,\lambda t^2,t^3\) di
\(F=4U^3-36UT^2+3v(U^2+3T^2)-v^3/4+3fvg\). Si ottiene
\[
\begin{split}
 12B_0(\nu+1)&=\nu^2+3,\\
 \nu\mathfrak g+(\nu-12B_0)\mathfrak f&=
       \epsilon\,6 C_0(4 B_0-1),\\
 3\mathfrak f\mathfrak g &=(4B_0-1)\,[9C_0^2-(B_0+1/2)^2] .
\end{split}
\]
Perciò \(\nu\ne-1\). Se \(\nu\notin\{0,3\}\), si divide per le due quantità nonzero \(\nu\) e \(\nu-12B_0=(\nu-3)/(\nu+1)\). Le due variabili normalizzate hanno somma \(2\epsilon C_0\) e prodotto \(C_0^2-(B_0+1/2)^2/9\), quindi
\[
 \frac{\mathfrak f}{\nu}=\epsilon C_0\ \pm\frac{B_0+1/2}{3},\qquad
 \frac{\mathfrak g}{\nu-12B_0}=\epsilon C_0\ \mp\frac{B_0+1/2}{3}.
\]
Per ν=0, B₀=1/4 e \(\mathfrak f=0\), l'altro libero; per ν=3, B₀=1/4 e \(\mathfrak g=0\), l'altro libero. Lo script fmm_C873_j2_two_plane_binary_cert.py controlla esattamente le sei componenti e le sostituzioni in queste carte. Sono le soluzioni delle due cubiche sui kernel **separatamente**, non dell'accoppiamento fra fasi, del Gram fisico o del tensore intero. Nessun rank22 globale.
