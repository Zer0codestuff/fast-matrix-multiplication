# C840 · W4/J1, maschera due: forma normale esatta della carta Borel rimasta

Contesto C839: i due slot α attivi sono 1,2, il solo γ≠0 è sul 3, \(\beta=b_3|V\) è interna e annulla X; \(V_0=\ker\beta=R_B+X\). Riscalo α₁=α₂=1 e \(f(x_0)=f_0\ne0\). Il momento C838 dà \(a_3=c_1 b_1+c_2 b_2\) su V e \(v=-(b_1+b_2)/f_0\) su V. Scrivi h=r₁₁ sul Borel interno, esteso zero su X. Per C839 l'identità \(F+3g(2h^2-H_{\rm diag})=0\) su V₀ forza h a discendere al raw; \(g|V_0\ne0\). L'immagine raw W₀ di V₀ ha dimensione esattamente **3**: C839 dà ≤3, e contiene il piano X iniettivo più la coordinata h nonzero che annulla X.

## Due forme ordinarie aggiuntive forzate

Il ker raw su V₀ è una retta che proietta sul nilpotente \(N\) normale a β (G=2h²). Prendi \(d_0=N+x\) raw spento. La riga della slice su V è \(\mathrm{tr}(N\,\cdot)\propto b_3\), quindi \(a_1(d_0)=a_2(d_0)=0\), \(a_3(d_0)\ne0\). La colonna è la stessa covariante; \(b_3(d_0)=0\) e \(v(d_0)=0\), da cui \(b_1(d_0)=-b_2(d_0)\ne0\). Segue \(a_1-a_2\propto\beta\) su V e \(c_1\ne c_2\). Pertanto
\[
 S_P|V_0^2=-f_0 a_1\otimes v,\qquad
 H_P|V_0^2=2h\otimes h+f_0 a_1\otimes v .
\]
Anche \(a_1|V_0\) è raw; v nonzero su V₀ perché le b_i sono una base su R e b₁+b₂ non è multiplo di b₃. La direzione e_f è in W₀, con h=v=0. L'iniezione di W₀/e_f nelle tre coordinate (u,w,v) usa che in U (iperpiano con ℓ_g≠0) g è lineare in u,w,v.

## Coordinate del piano centrato

Su W₀∩ker v la cubica raw è zero, quindi u,w proporzionali; H diagonale lì è 2h². Se h fosse proporzionale a v, su tale piano u=w=0, dunque (u,w,v) su W₀ avrebbero rango≤1, assurdo. Quindi h,v sono due coordinate indipendenti. Scegli una fase Fourier perché w=−u su ker v, e scrivi \(u=\varepsilon h+U_1 v,\ w=-\varepsilon h+W_1 v,\ \varepsilon^2=1\). Definisco \(s=U_1+W_1,\ t=U_1-W_1,\ \delta=\omega-\omega^2\). Allora
\[
 g=A h+B v,\qquad A=\varepsilon(\delta s-t).
\]
La seconda formula confronta il coefficiente v⊗h della riga di H: deve essere zero nel pezzo che resta dopo 2h⊗h. Nel cubico, \(L_0=u+w-v/2=(s-1/2)v\). Cancellando v nell'identità fisica si ottiene
\[
 2(s-1/2)L_1L_2 =
 3(A h+Bv)\big[(A+2\varepsilon t)h+(1/2-2U_1W_1+B)v\big].
\]
Il coefficiente h² impone \(t^2=1-2s-3s^2\). Gli altri due sono
\[
 s\big[\delta(-B+s^2+s/2-1/2)+t(1/2-s)\big]=0,
\]
\[
 3B^2/4-3Bs^2/2-3Bs/4+3B/4+s^3-3s/4+1/4=0.
\]
Le due relazioni sono indipendenti dal segno ε (il coefficiente hv ha fattore ε). Per s nonzero danno B razionalmente in s,t; per s=0 restano t²=1 e \(3B^2+3B+1=0\). Questa è una parametrizzazione necessaria, non un'esclusione, ancora da accoppiare al radicale y₀ e al wedge opposto.

Un ulteriore dato terra-terra: se B≠0, \(g(N)=h(N)=0\) implica v(N)=0. Se inoltre v|X≠0, il sollevamento dark \(N+x\) ha x∥x₀, perciò M(N) è pura-f (eventualmente zero). In tal caso il momento \(T(x_0,N,z)=0\) estende su tutto D l'identità
\[
 b_1(N)(g_1-g_2)+\gamma_3 a_3(N)b_3+\beta_5(x_0)g_5(N)\alpha_5=0 .
\]
Qui \(b_1(N)=-b_2(N)\ne0\). L'ultimo termine Q-only non va scartato: il forward opposto lo spegne, questo no.
