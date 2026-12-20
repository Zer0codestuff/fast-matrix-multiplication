# C871 · J1 a un solo asse puro: il difetto rango uno ha riga già fissata dal lato mancante

Contesto C867, W5 J1; dopo dualità l'asse Q-only x₀ è puro f. \(B=\beta_P-F_Q\) ha rank6, radicale destro x₀, sinistro y₀ (l'asse Q-only opposto). Scrivo \(H=U_A C U_B^t\) come in C867, e \(S_0=B-H\) rango3. Poiché \(U_B^t x_0=0\), il calcolo sotto non presume \(M(y_0)=e_g\). Il caso nuovo è \(q^t=y_0^t U_A\ne0\).

Scegli \(\theta(x_0)=1\) e \(\ell\) con \(y_0^t\ell=1\), \(\ell\notin\operatorname{im}S_0\); una scelta concreta usa la dyade Q-only con \(\alpha_5\) fuori dallo span a_P, per indipendenza delle cinque famiglie. Completa
\[
           \widetilde B=B+\ell\theta^t .
\]
È invertibile (quotiente per x₀ e nuovo asse sinistro). \(\widetilde B-H=S_0+\ell\theta^t\) ha rango4: \(\theta\) non appartiene allo spazio riga di \(S_0\) perché \(S_0x_0=0\), e \(\ell\) è indipendente dallo spazio colonna. Per la corrispondenza dei kernel di C867, il difetto 4×4
\[
            \mathscr D=C^{-1}-U_B^t\widetilde B^{-1}U_A
\]
ha rango **esattamente uno** (kernel dim3, non soltanto un minore numerico). La stessa identità vale per ogni completamento consentito.

Ora sostituisco \(\ell\) con \(\ell+B w\), w arbitrario in aperto nonvuoto, mantenendo il valore su y₀ e l'indipendenza dallo spazio colonna. Poiché
\(\widetilde B^{-1}\ell=x_0\), \(y_0^t\widetilde B=\theta^t\), e \(\widetilde B^{-1}B w=w-\theta(w)x_0\), l'identità di Sherman–Morrison ha denominatore 1 e dà
\[
 \mathscr D_{\ell+Bw}=\mathscr D_\ell+(U_B^t w)q^t.
\]
Qui U_B ha rank4 sullo spazio intero, per W5. Perciò \(\mathscr D_\ell+cq^t\) ha rank≤1 per ogni c∈K⁴, per identità polinomiale dei minori (o aperto denso). Se la riga di \(\mathscr D_\ell\) non fosse precisamente Kqᵗ, scegli c indipendente dal suo fattore colonna: la somma avrebbe rank2. Conclusione esatta:
\[
      \operatorname{row}\mathscr D_\ell=\mathbb K\,q^t,\qquad
      \mathscr D_\ell\,\ker q^t=0 .
\]
Vale sopra ℂ e vale anche con blocco interno singolare e kernel raw non grafico. In particolare, nel caso a un solo asse puro si ha piena compressione inversa su tre direzioni raw, e l'unica direzione di difetto è prescritta dal raw di y₀, non una scelta libera di rango uno. Se \(q=0\) (due assi puri), resta l'identità C867 senza prescrizione della riga. Nessuna chiusura del rank22 globale.
