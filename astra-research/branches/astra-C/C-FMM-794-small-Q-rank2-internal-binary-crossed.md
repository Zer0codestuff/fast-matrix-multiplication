# C794 · Binaria Q interna con rette h,k incrociate: resta un solo orientamento della singleton

Contesto C793, ma kh=0. Qui scegli `h=E₁₃,k=E₃₂,x=E₂₃,y=E₃₁`, quindi le coppie fisiche sono h↔y, x↔k. Le radici raw α,γ sono opposte ed e=0, e `v=h*/c+k*/d+U x*+V y*+n`. Le famiglie Q hanno gli stessi supporti di C793, A_Q=span(y*,k*−dv) e B_Q=span(x*,h*−cv), perché ora
`S_Q=y*⊗(h*−cv)+(k*−dv)⊗x*`.

Risolvendo L_P come controimmagine di A_Q, scrivi (p,q)=H_P(F(z),G(z))ᵗ. Si ottiene `r=p r_u+q r_w+c z_y r_n, z_k=p+c U z_y`. L'identità sulla coordinata G, imposta da dim L_P=4, dà
`H_P⁻¹[2,1]=⟨u,w⟩, H_P⁻¹[2,2]=⟨w,w⟩, 1+c⟨w,n⟩=0`.
Il duale dà `H_P⁻¹[1,1]=⟨u,u⟩, 1+d⟨u,n⟩=0`. Dunque con ξ=(H_P⁻¹)₁₂−⟨u,w⟩≠0:
```
L_P = span(r_u+k, r_w+ξx, h, y+c(r_n+x/d+Uk))
K_P = span(r_w+h, r_u+ξy, k, x+d(r_n+y/c+Vh)).
```
In particolare r_u+k∈L e r_w+h∈K sono nei kernel di tutte le ordinarie: v, a, b di Q si annullano su ambedue per le due nuove identità con n. Le pure cubiche sono zero, quindi le loro immagini H_P⁻¹ e_x, H_P⁻ᵀ e_y sono ancora due radici della singleton, che obbligano F,G a due differenze delle tre raw. Ma questa volta i due ordini con h ripetuto indirettamente (T(h,r_u+k,r_u+k)) e il duale (T(k,r_w+h,r_w+h)) impongono **entrambi** la componente 21 zero: i due duali sono triangolari superiori perché l'asse k è e₂* e h è e₁ in entrambe le contrazioni. Raw P e Q sono zero in tali ordini, e la B (risp. A) di ciascuna ordinaria è zero su tutti gli ingressi. 

Dunque ⟨u,w⟩=2 d_u d_w=±κ, dove κ=1/(abm), aF,bG sono le due differenze fissate e m la massa raw. Nel primo orientamento H_P⁻¹[2,1]=2κ è incompatibile; nel secondo è −κ e forza precisamente 2d_u d_w=−κ (la carta precedentemente detta sign +1). Ne segue ξ=3κ. Il segno è valido senza normalizzare a,c,d: in questa carta la normalizzazione simultanea di h,k e delle tre scale raw va conteggiata separatamente.

Come C793, si può cercare la non-esistenza di una direzione centrale invisibile alle P-only nel blocco L_P×K_P, imponendo entrambi i margini che annullano le gambe Q. La carta non è ancora esclusa.
