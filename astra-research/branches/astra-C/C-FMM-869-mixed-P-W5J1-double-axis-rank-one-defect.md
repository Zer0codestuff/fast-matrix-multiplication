# C869 · J1 non grafico a due assi puri: difetto di rango uno annulla v e obbliga un piano interno indefinito

Contesto C867/C868, W5 J1 non grafico, entrambi gli assi Q-only puri x₀=f, y₀=g. Le cinque covariate raw sono indipendenti e \(M(E)\) è il piano generato da e_f,e_g più una direzione centrata nonzero. C868 vieta v cieco, quindi \(v|E=v_1\chi\) con \(v_1\ne0\). I quozienti distinti destra/sinistra per x₀,y₀ rendono B=β_P−(Q misto) invertibile 6×6. I tre covettori centrati annullano x₀,y₀ e sono legittimi su entrambi i lati. Rappresento \(\langle U,T\rangle=\langle\Re u,\Im u\rangle\) e sostituisco
\[
  \widehat U=U-(U_1/v_1)v,\qquad \widehat T=T-(T_1/v_1)v .
\]
Sono puramente interne e indipendenti (anche modulo v, per W5). La stessa sottrazione su entrambi i lati lascia invariata la parte 3×3 centrata di C⁻¹: v vi ha riga e colonna nulle. Il blocco (U,T) di C⁻¹ ha parte simmetrica \(-I/8\) e skew nonzero.

Per il pairing inverso di B, ogni accoppiamento che coinvolge un covettore puramente interno si calcola sul blocco \(G_R^{-1}\); perciò è simmetrico tra \((\widehat U,\widehat T,v)\) quando almeno un membro è uno dei primi due. Per C867 la matrice di difetto
\(D=C^{-1}-U_B^t B^{-1}U_A\) ha rank≤1 e il suo blocco centrato ha skew nonzero situata esattamente sul piano delle prime due coordinate. La skew di una matrice di rango1 \(ab^t\) con a,b indipendenti ha per supporto \(\langle a,b\rangle\); dunque sul blocco centrato i due fattori sono entro quel piano, e la terza riga/colonna è zero. Poiché il blocco centrato non è zero e il rango totale è uno, la riga e colonna v sono nulle **in tutta la matrice di difetto**.

Quindi, accoppiando sempre nei due quozienti appropriati:
\[
 v^tB^{-1}v=0,\qquad
 G_R^{-1}(\widehat U,v_R)=G_R^{-1}(\widehat T,v_R)=0,\qquad
 \langle v,f\rangle_{B^{-1}}=\langle g,v\rangle_{B^{-1}}=1 .
\]
In coordinate duali x₁,y₁ dell'asse Q misto, con λ_X=v(x₁), λ_Y=v(y₁) entrambi nonzero, la prima equazione è
\[
         G_R^{-1}(v_R,v_R)+(1-1/d)\lambda_X\lambda_Y=0 .
\]
Inoltre il blocco 2×2 di difetto in \((\widehat U,\widehat T)\) ha rango uno e skew nonzero, quindi la sua parte simmetrica ha firma (1,1). Infatti per \(ab^t\) con a,b indipendenti il simmetrico è congruente alla matrice antidiagonale. Ne segue che il Gram di \(G_R^{-1}\) su \(\langle\widehat U,\widehat T\rangle\) **non può essere nonnegativo**: sottrarlo da \(-I/8\) produrrebbe due direzioni negative. Se \(v_R\ne0\), quel piano è esattamente \(v_R^\perp\); poiché la firma interna è (2,1), v_R deve essere **spacelike**, con norma strettamente positiva (sia un v_R timelike sia un v_R nullo rendono il piano nonnegativo). In questo caso \(d\ne1\). Se \(v_R=0\), necessariamente \(d=1\). 

Questo è un gate esatto, non una chiusura del caso con due assi. Riduce i rami reali a (v_R=0,d=1) o (v_R spacelike,d≠1), con un difetto centrato 2×2 non simmetrico rango uno e quattro uguaglianze inverse in v. Nessun rank22 globale.
