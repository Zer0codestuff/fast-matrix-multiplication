# C879 · Un singolo momento esclude il pilot C878 e forza le gambe interne singolari

Contesto J2 non grafico W5, C872/C873. Scrivo \(K_0=\ker a_{\rm P}=B^{-t}\operatorname{span}(U,T,v,g)\), \(L_0=\ker b_{\rm P}=B^{-1}\operatorname{span}(U,T,v,f)\), entrambi di dimensione4 (qui non si impongono gli assi Q). I vettori r e s di C872 sono fisicamente interni e appartengono rispettivamente a K₀,L₀. 

Per ogni z∈K₀ il momento fisico \(T(z,r,r)=\operatorname{tr}(zr^2)=0\), dato che r² è scalare sul blocco 2×2 e z_R è traceless. Le P-only muoiono su tutte le rotazioni (a annulla z,r) e le Q muoiono su tutte le rotazioni perché a_Q,b_Q annullano r interno ripetuto. Ne segue \(Q_{Mr}|_{M(K_0)}=0\). Dualmente \(Q_{Ms}|_{M(L_0)}=0\). Queste sono nuove ipotesi **sul tensore**, più forti delle cubiche sulle due rette/piani C873. Prendo \(z=B^{-t}v\in K_0\): la compressione C867 e il fatto che le coppie inverse con v sono simmetriche (C872, non grafico) danno \(M(z)=e_f+e_g\). Lo stesso vale per \(B^{-1}v\in L_0\). Quindi
\[
                        f(r)+g(r)=0,\qquad f(s)+g(s)=0 .
\]
Per il pilot reale C877–C878, il primo membro è \(\sqrt{231}/84+7/36\ne0\). Così il precedente minore 78×78 è spiegato già da **un solo momento**, senza ricorrere all'intero spazio di correzione.

## Forma locale della ipersuperficie raw su K₀, L₀

Se \(z=B^{-t}h\), \(h=\gamma^t m+\nu v+\zeta g\), la compressione dà \(m(z)^t=\gamma^tJ_m,\ v(z)=\zeta,\ f(z)=\nu-\zeta/2\). Per C872 le coppie esterne con g hanno skew di \(b^t m\), perciò \(g(z)=[h,g]=\nu+\gamma^t(J_m-J_m^t)b+\zeta[g,g]\). Con \(m(r)=(B_0,C_0)\), \(b=-C_m^tm(r)\), si ottiene sull'intero raw di K₀
\[
 g=f+12(UC_0-TB_0)+(g(r)-f(r))v .
\]
Dualmente su L₀ \(f=g+12(B_0T-C_0U)+(f(s)-g(s))v\), usando \(B_0,C_0=m(s)\) nel proprio frame. In particolare i due piani di cubica si trovano dentro ipersuperfici raw ben determinate.

Sulle carte non eccezionali di C873, \(f(r)+g(r)=0\) determina \(C_0=T(r)\) univocamente:
\[
  C_0=-\epsilon\,\frac{(\nu+3)(\nu^2+3)}{36(\nu-1)(\nu+1)}
\]
dove qui \(\epsilon\) è il segno ± della branca K (il frame ha \(T(k)=+1\)); per s nel frame con \(T(l)=-1\) si ha il segno opposto. Dalla condizione somma, ν=1 è impossibile, ν=−3 fa coincidere la somma a zero senza fissare il C₀ qualora non escluso da altre proprietà (è escluso nelle carte scalar generiche C875). Per ν=0,3 già C873 dà B₀=1/4 e il momento forza entrambe le gambe f,g a zero; derivando ancora in U sulla ipersuperficie, \(C_0^2=1/16\). I coefficienti derivati in U,T sul ramo generico sono verificati da fmm_C879_kernel_cubic_singularity.py; si annullano identicamente dopo la sostituzione di C₀ e non aggiungono un vincolo ulteriore lì. Nessuna chiusura del formato globale.
