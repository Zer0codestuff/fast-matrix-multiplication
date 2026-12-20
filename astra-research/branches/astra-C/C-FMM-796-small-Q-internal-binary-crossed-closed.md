# C796 · Chiusa tutta la binaria Q interna con rette h,k incrociate

Contesto C794: `h=E₁₃,k=E₃₂,x=E₂₃,y=E₃₁`, `α+γ=−1, αγ=1/3`. In unica orientazione residua i due duali sono superiori, a d_u=b d_w≠0 e ξ=3κ≠0. Il supporto Q è `A_Q=span(y*,k*−dv), B_Q=span(x*,h*−cv)`. Le tre centrali P-only devono annullarsi su un t nonzero in span(P,R'), dove `t=A P+r−N(ch+dk), N=n(r)` e entrambe le famiglie Q annullano il centro (le gambe ordinarie annullano P). La slice residua (traccia meno i due raw) deve quindi zero su (L_P∩ker A_Q)×K_P e L_P×(K_P∩ker B_Q), stesso argomento C795.

Qui queste intersezioni contengono:
```
Z₁=r_w+ξx+ρh, ρ=1−cξU;     Z₂=r_u+k+(c/d)h       nel primo argomento;
W₁=r_u+ξy+σk, σ=1−dξV;     W₂=r_w+h+(d/c)k       nel secondo.
```
La verifica diretta usa solo le identità n(r_u)=−1/d, n(r_w)=−1/c. Come C795, le coppie (Z₁,r_w+h) e (r_u+k,W₁) impongono `a u(r)=9A,b w(r)=−9A`: i prodotti R² hanno esattamente tr(r_w²) A e tr(r_u²) A, il solo termine extra lungo h/k non accoppia il centro incrociato, e le immagini singleton sono le stesse di C795.

Nella coppia (Z₂,k) il prodotto fisico vale (c/d) r₂₁: infatti Z₂k=(c/d)E₁₂. Il raw P svanisce perché k è cieco. I tre ingressi hanno forme binarie Q tutte sulla stessa lista (α,1,γ), con scalari rispettivamente 1/d,1/d,−N. Raw Q dunque zero poiché 3αγ−1=0. Si ricava r₂₁=0.

I due duali superiori danno a u(r)=2a d_u r₁₁, b w(r)=2b d_w r₁₁, e a d_u=b d_w≠0. Le due equazioni di sopra forzano A=r₁₁=0. Nella coppia (Z₁,k), la traccia fisica è ora zero `[ξ(A−r₁₁)+ρr₂₁]`; raw P zero. Il raw Q è −ξαN (Z₁ vede solo g=dξ, k vede f=α/d, t vede v=−N). Ne segue N=0 perché ξα≠0. Dunque t=r=ζ E₁₂ con ζ≠0. I due raw ora si annullano sull'intero centro: singleton per triangolarità, binario per N=0 e perché t è interno. Ma la coppia (Z₁, r_u+ξ y) è nel margine vietato, e il coefficiente fisico `tr[Z₁(r_u+ξ y)t]=ζ ξ²` è nonzero (contributo x y sul blocco 21). Contraddizione.

**Stato:** la binaria Q interna resta soltanto con h,k fisicamente accoppiati (C793/C795); la tripla raw3 Q interna C766 resta. Non un lower bound globale rank22.
