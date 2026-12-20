# C843 · W4/J1 con due radicali ambiente: criterio esatto per la sola intersezione dei kernel

Contesto C842, W4/J1. Scrivi \(U=M(D)=\ker\ell\) con \(e_f,e_g\in U\). Per C834, \(\ell=\ell_u u+\ell_w w+\ell_v v\), e \(\ell_u\ell_w\ne0\) perché H ha rank3. Poiché i due radicali del pairing ristretto sono ormai proprio quelli ambiente, gli assi Q-only sono x₀ pura f e y₀ pura g. Anche qui i P-only hanno b|X a scala della sola \(\beta_4\), e a|Y a scala della sola \(\alpha_4\) dello slot misto.

## Se K∩L≠0, possibile solo la fase Fourier accoppiata

Per un r∈K∩L nonzero, r è interno. Sul raw z=M(r), \(\Omega_z|U=0\) perché le due righe H coincidono con il pairing fisico interno. Inoltre \(Q_z|U=0\) perché tutte le ordinarie muoiono su (r,r,d), e \(r^2\) è scalare su Mat₂, con \(\operatorname{tr}(r^2d)=0\) su D. Quindi C827 con U iperpiano. Dalla contrazione skew, i coefficienti lungo f,g valgono \(-v(z),v(z)\), mentre la normale \(\ell\) non li contiene. Segue \(v(z)=0\).

Se \(\Omega_z=0\) ambiente, z è e=(0,0,0,1,1) a scala, ma \(Q_e=dv\) non annulla U (per \(\ell_u\ell_w\ne0\)). Se \(u(z)=w(z)=0\) e la contrazione nonzero, essa sarebbe lungo dv, ancora vietata. Rimangono u,w nonzero con
\[
 u^2=-\delta\tau w,\quad w^2=\delta\tau u,\quad
 w^3=-u^3,\quad w/u=-\ell_u/\ell_w.
\]
Dunque **\((\ell_u/\ell_w)^3=1\)** è condizione necessaria. In questa carta r è semisemplice perché \(H(z,z)=-2uw\ne0\). Inoltre \(K\cap L\) ha dim≤1: se fosse un piano, la sua immagine coincidirebbe col radicale di \(\Omega|U\) (dim2), che contiene e, già escluso dal cubico.

## Conseguenze fuori dalle tre fasi

Se \((\ell_u/\ell_w)^3\ne1\), i due kernel sono disgiunti e C835 trasferisce il suo argomento di grafico senza usare il numero di radicali: le due ali raw sono disgiunte, \(D_0\to R\) isomorfismo, e \(\operatorname{row}S_P\cap\operatorname{ann}X\) non contiene pure Y* (duale sulle colonne). Seguono anche qui le tre basi a_i|R,b_i|R. C835/C836/C838 si trasferiscono al puro-f x₀ (e dualmente al puro-g y₀), perché in quelle prove il solo uso del radicale opposto misto è nella precedente giustificazione del grafico, ora sostituita. Quindi ciascuna maschera ha supporto uno o due, con un unico centro P visibile fuori maschera; le sue normali su R identificano i due Borel fisici rispettivi. **Non** si trasferiscono C839/C842 senza modifica: il loro passo cruciale usava rispettivamente \(\ell_g\ne0\) ed \(e_g\notin U\).

Restano la fase speciale accoppiata, e il sistema dei due Borel nel grafico generico. Nessuna chiusura dell'intera carta.
