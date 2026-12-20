# C827 · Misto P grande: gate differenziale esatto sui due sottospazi unilaterali

Contesto C825/C826. Scrivi \(V=R+X,\ U=\operatorname{im} M(V)\), dove \(M\) porta nelle cinque coordinate raw \((u,w,v,f,g)\); qui \(U\) è un sottospazio del modello ambientale 5D \(E\), anche se il supporto totale è minore. L'analogo si ottiene dualizzando su \(R+Y\). Siano \(a_i,b_i\) le tre P-only, con \(g_i(P)=1\). Non si assume che gli altri due slot abbiano \(g_i(P)=0\): le loro \(a_i\) sono su Y* e muoiono su tutto V.

Definisci \(F=2(u^3+w^3)+3vuw-v^3/4+3fvg\), \(Q_z=(d F)_z/3\), \(\Omega=H_P-H_P^t\) e \(\delta=\omega-\omega^2\), \(\delta^2=-3\). Si hanno
\[
Q_z=(2u^2+vw,2w^2+vu,uw-v^2/4+fg,vg,vf),\quad
\Omega(z,\cdot)=(-2\delta w,2\delta u,f-g,-v,v).
\]
La vera traccia \(\operatorname{tr}(k^2d)\) è zero per \(k,d\in V\): i blocchi X sono strettamente triangolari e \(r_k^2\) è scalare. Quindi per \(k\in K\) la restrizione del raw ripetuto a \((k,k,d)\) è
\[
Q_{Mk}(Md)=-\sum_i b_i(k)g_i(k)a_i(d).
\]
Analogamente \(\Omega(Mk,Md)=\sum_i a_i(d)b_i(k)\) perché il Gram fisico è simmetrico su V. L'iniezione \(M|K\) viene da C825. Quindi ogni punto nonzero \(z=Mk\) con \(k\in K\cap\ker b_{\rm P}\) deve avere \(Q_z|U=\Omega(z,.)|U=0\).

## Conseguenze rigorose di rango

- Se \(\dim U=5\), nessun punto tale: \(\Omega\) ha radicale \(\mathbf C e\), \(e=(0,0,0,1,1)\), ma \(Q_e=dv\ne0\). Dunque le tre b P-only ristrette a K hanno rango 2.
- Se \(\dim U=4\), il rango sul kernel è **almeno 1**. Infatti, se tutte b_i annullassero K, \(M(K)\) sarebbe il radicale (2D) di \(\Omega|U\); rango strettamente positivo perché in E la dimensione isotropa massima è 3. Affinché U abbia radicale nonzero deve contenere e, altrimenti proietta isomorficamente su \(E/\mathbf Ce\) simplettico; dunque \(e\in M(K)\). Ora \(Q_e|U=0\) forza \(U=\ker v\). Su questo iperpiano il radicale è precisamente \(u=w=v=0\), e le righe \(H_P(MK,.)\) sono tutte multiple di v (persino estendendo all'intero E). Contraddice il rango fisico 2 di \(\beta_P(K,.)\).
- Per un asse \(x_0\in X\) completamente raw spento vale C695 senza cambiare dimostrazione (il foglio non usa che i due raw siano triplette: su V, e sul triplo con \(x_0\), ambedue scompaiono). In particolare, se \(\dim U=4\), esso impone rango **esattamente 1** delle tre b su K, e lascia un punto unico \([z]\subset M(K)\) del tipo sopra. Vale anche se i due Q-active sono simultaneamente P-attivi: in C695 la slice su V esclude tutte le a Q, e nel momento \(\operatorname{tr}(r x_0 y)\) gli slot Q muoiono in ogni ordine perché \(a_Q(r)=b_Q(r)=a_Q(x_0)=b_Q(y)=0\).

## Punti possibili in un iperpiano U

Se \(\Omega_z=0\), \(z\propto e\) e \(U=\ker v\). Se \(\Omega_z\ne0\), allora \(U=\ker\Omega_z\) e serve \(Q_z=\tau\Omega_z\). Le equazioni sono
\[
2u^2=-(v+2\delta\tau)w,\quad 2w^2=-(v-2\delta\tau)u,\quad
uw-v^2/4+fg=\tau(f-g),\quad v(g+\tau)=v(f-\tau)=0.
\]
Con v nonzero, \(f=\tau,\ g=-\tau,\ uw=v^2/4+3\tau^2\). I due modi u,w sono entrambi nulli, oppure entrambi nonzero e
\(u^3=-(v+2\delta\tau)(v^2+12\tau^2)/8\), dualmente per w. Con v=0, i due modi sono entrambi nulli oppure nonzero con \(uw=3\tau^2\); in entrambi i casi \((f+\tau)(g-\tau)=-uw-\tau^2\). Queste forme normali sono necessarie, non una chiusura dell'ala singolare.

Più generalmente, per ogni slot i e ogni \(k\in K\), i tre coefficienti delle quadratiche Q lungo le tre \(a_i|V\) devono essere divisibili rispettivamente per \(b_i|K\) (e identicamente nulli se \(b_i|K=0\)). È un filtro per collegare al kernel duale e alle rotazioni esterne, anche senza un asse raw spento.
