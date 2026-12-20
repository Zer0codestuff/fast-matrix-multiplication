# C860 · W5/J0 non grafico: forma esterna a una coordinata centrata e due eccezioni alle maschere

Contesto ultimo J0 dopo C859. W5, due ali iniettive, nessuna Q-active P-attiva. x₀ pura f, y₀ pura g (C834), scala f(x₀)=g(y₀)=1. Qui si assume inizialmente l'intersezione alare di dimensione uno; C861 esclude poi l'alternativa di coincidenza totale. Nel caso 1D scegli un generatore dark \(d=x_1-y_1\) con \(x_1\in X,y_1\in Y\), e \(M(x_1)=M(y_1)=z_1\) con proiezione centrata nonzero. Scrivi \(u|E=u_1\chi,\ w|E=w_1\chi,\ v|E=v_1\chi\) per E=X+Y, con \(\chi(x_1)=\chi(y_1)=1\) e \(\chi(x_0)=\chi(y_0)=0\). Le f,g restano indipendenti assieme a \(\chi\). In particolare
\[
 F|E=\big[2(u_1^3+w_1^3)+3v_1u_1w_1-v_1^3/4\big]\chi^3
        +3v_1\chi f g .
\]
Le due famiglie P-only su X per b e su Y per a hanno rango1 e uccidono rispettivamente x₀ e y₀, dunque sono \(b_i|X=B_i\chi|X,\ a_i|Y=A_i\chi|Y\). Scrivi \(a_i(x_0)=\alpha_i,\ a_i(x_1)=\tilde a_i,\ b_i(y_0)=\zeta_i,\ b_i(y_1)=\tilde b_i\).

## Spazi puri e deviazioni dalle equazioni del grafico

Le righe \(S_P(D_0,.)=\beta_P(D_0,.)\) sono esattamente la parte delle righe ordinarie che annulla X (dim2), e similmente colonne. Quindi lo spazio riga P-only incontra Y* in **esattamente** \(\mathbf C(y\mapsto yx_1)\), e lo spazio colonna incontra X* in \(\mathbf C(x\mapsto y_1x)\), perché la proiezione D₀→R ora ha kernel d. Le uniche relazioni fra \(b_i|V\) (V=R+X) e fra \(a_i|V'\) (V'=R+Y) hanno vettori rispettivamente
\[
 a(d)=\tilde a-A,\qquad b(d)=B-\tilde b .
\]

I momenti fisici \(T(x_0,x_0,z)=T(y_0,y_0,z)=0\) hanno raw zero (pura f o pura g due volte). Dopo proiettare modulo i supporti esterni Q essi impongono esattamente
\[
 \alpha_i g_i(x_0)=\lambda_x(\tilde a_i-A_i),\qquad
 \zeta_i g_i(y_0)=\lambda_y(B_i-\tilde b_i).
\]
Se \(\lambda_x\ne0\), x₀ deve avere supporto pieno nei due covettori X della slice Q: infatti la combinazione \(\sum b_Q(x_0)g_Q(x_0)a_Q\) dev'essere un multiplo nonzero del puro \(y\mapsto yx_1\), e se il supporto di x₀ fosse singleton, anche x₁ sarebbe nella stessa retta fisica (basi Q biortogonali), impossibile. Analogo per y₀. Se λ=0 da un lato, si recupera la maschera disgiunta dei centri, ma non l'indipendenza unilaterale b|V/a|V'.

Alcuni coefficienti esatti della slice P usando la stessa normalizzazione:
\[
 \alpha\cdot\zeta=y_0x_0,\quad
 \alpha\cdot\tilde b=y_1x_0-v_1,\quad
 \tilde a\cdot\zeta=y_0x_1-v_1,\quad
 \alpha\cdot B=A\cdot\zeta=-v_1,\quad
 A\cdot B=-H(z_1,z_1).
\]
Nessuna chiusura ancora, ma il residuo non grafico ora è un solo blocco esterno centrato, con due eccezioni mascherate controllate da λ_x,λ_y. Non si presume che questi scalari valgano zero. Rimane il caso di coincidenza totale delle ali raw oltre a J1/J2.
