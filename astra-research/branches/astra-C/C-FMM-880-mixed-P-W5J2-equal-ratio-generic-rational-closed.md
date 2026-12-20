# C880 · J2 non grafico, rapporti uguali: carta generica interamente chiusa sopra Q

Ambito C872–C879: W5 J2 non grafico, \(d_1=d_2=d\); Gram kl indipendente, cioè fuori dagli estremi d=2 o d=1/2 nelle fasi relative interessate; entrambe le cubiche di kernel non eccezionali \(\nu_K,\nu_L\notin\{0,3\}\). Qui la chiusura è **razionale** e non copre gli estremi o le eccezioni. C874 già esclude fase1. C875 impone entrambi i segni + e \(\nu\ne-3\). C879 impone \(\nu\ne1\) e fissa \(C_0\); \(\nu=-1\) già escluso da C873. Chiamo \(n=\nu_K,m=\nu_L\) solo in questa nota.

## Le due altre rette cubicamente nulle

Oltre a K=K₀∩(R+X), esiste il piano \(K^\dagger=K_0\cap(R+Y)=\langle r,B^{-t}h_L\rangle\). Infatti per \(z=B^{-t}h\) la sua componente X è \(h_Y\), annullata precisamente da h_L e dalla direzione pura interna q. Similmente \(L^\dagger=L_0\cap(R+X)=\langle s,B^{-1}h_K\rangle\). La cubica fisica è zero sui due piani (matrici triangolari a blocchi con R=sl₂); le P-only muoiono tutte, per K₀/L₀, e le Q muoiono per b_Q su R+Y e a_Q su R+X. Quindi **anche queste** due cubiche raw devono annullarsi.

Per \(K^\dagger\), la direzione k′ ha \(m(k')^t=\gamma_L^tJ_m,\ v(k')=0,\ f(k')=m\), e \(g(k')=m+12(U(k')C_0-T(k')B_0)\) da C879. Dualmente in L† si usa \(B^{-1}h_K\) nel frame dell'altra fase. Le componenti di ordine 3 e di primo ordine nella direzione del piano sono già fissate dai vincoli C873/C879; per il certificato basta il coefficiente \(\lambda^2t\) su \(\lambda k'+tr\) e sull'analogo L. Dividendo per 3, per z=k′ il coefficiente è
\[
 4B_0U(z)^2-12B_0T(z)^2-24C_0U(z)T(z)
    +U(z)^2+3T(z)^2+f(z)g(z).
\]
Il calcolo esatto nell'eseguibile fmm_C880_alternate_plane_cubic.py dà, coi segni +:
- fase 0: prodotti \((m-n)(mn-m-n-3)\) su entrambi i lati, a meno di fattori nonzero;
- fase 2: entrambi hanno il fattore \(mn+m+n-3\); gli altri sono \(mn-m+n+3\) e \(mn+m-n+3\). Se questi ultimi muoiono entrambi, m=n e \(n^2+3=0\), impossibile sopra R.

Quindi restano le carte fase0 m=n o \(m=(n+3)/(n-1)\), e fase2 \(m=(3-n)/(n+1)\).

## Esclusioni esatte dalle due equazioni di Gram C874

Sostituisco \(C_0(r)=-z(n),\,C_0(s)=z(m)\), \(z(t)=(t+3)(t^2+3)/(36(t-1)(t+1))\), e le relazioni appena trovate. Lo script fmm_C880_equal_ratio_parametric_subcases.py verifica:

1. Fase0 m=n: 
\[
 \rho=-\frac{(n+3)^2(dn+d+(n-1)^2)^2}
                  {18d(d-2)(n-1)^2(n+1)^2}\le0
\]
per d nell'intervallo ammesso (d<0 oppure d>2), contro C874.
2. Fase0 \(m=(n+3)/(n-1)\): le due equazioni sono quadratiche in d, e il risultante dei numeratori primitivi è esattamente
\[
 9(n-3)^2(n+1)^4(n^2-3)(n^2+3)^3(n^2-6n-3).
\]
3. Fase2 \(m=(3-n)/(n+1)\): corrispondente risultante
\[
 9(n-1)^4(n+3)^2(n^2-3)(n^2+3)^3(n^2+6n-3).
\]
I contenuti tolti sono ±(n²+3), non possono introdurre zeri reali. I denominatori sono nonzero per i rami considerati. Su Q tutti gli zeri razionali dei risultanti sono tra i valori di n già esclusi; le quadratiche residue hanno solo radici irrazionali oppure nonreali. Dunque non c'è alcun d razionale possibile, indipendentemente dal requisito di norma C877.

**Conclusione:** nessuna formula sopra Q in J2/W5 non grafico **scalar generico**. Restano le eccezioni scalar \(\nu=0,3\) su almeno un lato, gli estremi del Gram, e i rapporti distinti (oltre W5 J1/J2 grafico e altre firme). Non è un lower bound rank22 globale.
