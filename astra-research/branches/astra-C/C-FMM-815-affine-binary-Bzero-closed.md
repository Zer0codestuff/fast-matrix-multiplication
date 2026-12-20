# C815 · Escluso B=tr(r_u r_w r)=0 nel residuo affine

Contesto C810/C811/C812: A,N,ξ,Z,U,V,p tutti nonzero, B può essere zero. Con B=0, r è nella span dei due duali, che sono indipendenti perché p nonzero. Da u(r)=9,w(r)=−9/b e m=2/3 deriva
`r=S(r_u−b r_w), S=−6κ/(κ+G), r₁₁=S D(1−sign), j=tr(r²)=−108κ/(κ+G)`.
Vale κ+G≠0 per nonzero valutazione nella direzione antisimmetrica, G≠κ perché j=−54 escluderebbe N²Z nonzero. Scrivi X=c v_c,Y=d u_b, XY=M=cd p, β=S/(cd K Z). Allora U=βY,V=−β bX, `sumXY=X+Y=N/(S β b)`, e la differenza W=Y−X soddisfa W²=sumXY²−4M.

Prendi i margini (L₂,r_w+x),(r_u+y,W₂); sostituendo `C₀=tr(r_u r_w r_n)=(p+q)n_D+d_w V+D U` e usando `tr(r_n r_w r)=−S C₀, tr(r_u r_n r)=S b C₀`, si ottiene
```
0=n_D[-S(p+q)+2N d_w Y/p]+βY[L−S D(1+sign)+N(1+p)Y/p],
0=n_D[ S(p+q)+2N D X/(bp)]−βX[L+S D(1+sign)+N(1+p)X/p].
```
Dopo dividere per βY e βX, la differenza è lineare in n_D:
`coef·n_D + rhs=0`,
`coef=−S(p+q)sumXY/(βM)+2S sumXY D(sign−1)/p`, `rhs=2L+N(1+p)sumXY/p`.

Se coef=0, per sign+ forza G=κ (impossibile). Per sign−, coef=rhs=0 fissa `Z=−4DS/[K(p+q)]` e `2κL+(1+p)K(κ−G)=0`; con N=(1+r₁₁−Z)/(α+1) il cubico esclude le quattro carte via gcd univarianti (script `fmm_binary_affine_Bzero_coef_exception.py`).

Se coef≠0, usa n_D=−rhs/coef. La somma dei due margini dà `A_s W+C_s=0` con `A_s=n_D S(p+q)/(βM)+N(1+p)/p, C_s=2n_D N D(1+sign)/(b βp)−2S D(1+sign)`. Il margine di norma, ⟨n,n⟩=−(1+1/ξ)UV−(3α+1)N/Z, ha parte nota `2n_D²(1+q/p)+2UV/p`; la parte restante è `4n_D βD/p·(Y−sign X)`. Per sign− dipende solo da sumXY, per sign+ è lineare in W. Si elimina W con potenze quadrate e combinazioni lineari, senza dividere per A_s,C_s o coefficienti di norma. Nei polinomi così ottenuti, prendi i risultanti con il cubico rispetto a N. I loro gcd univarianti in κ su Q(√−3) sono 1 (sign+), `(κ−1)(κ−1/3)^3` (0,−), `κ+1/2` (1,−), identici per i due segni D. Tutti i fattori residui sono già vietati (ξ=0 o p=0). Il replay `fmm_binary_affine_Bzero_exact_resultant.py` esplicita queste condizioni; log `C-FMM-815-Bzero-proof-*.log`. I test mod 1009 precedenti erano solo diagnostici e non entrano nella certificazione.

Resta soltanto p,B,A,N,ξ,Z,U,V tutti nonzero nella binaria accoppiata. Quindi le ragioni esatte C811 permettono ora l'eliminazione senza altre celle B/p. Nessun rank22 globale.
