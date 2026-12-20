# C810 · Affine Q binaria interna: escluso interamente N=0

Contesto C801–C809, A=1, m=2/3, a=1, D=d_u=±i√3/2, b=3/(2κ), N=0. Quindi Z=1+r₁₁≠0, ξ≠0, tr(r²)=−54, u(r)=9, w(r)=−9/b. Pongo `B=tr(r_u r_w r), L=5κ−(H_P⁻¹)₂₁=(3 o 6)κ`. Dai margini (L₂,k) e (h,W₂) e dai margini misti (L₂,r_w+x), (r_u+y,W₂):
```
⟨n,n⟩=−(1+1/ξ)UV,
tr(r_n r_w r)=U(B−L), tr(r_u r_n r)=V(B−L).
```
Per le ultime due, L₂ ha immagine raw −cU H⁻¹e_x, W₂ ha −dV H⁻ᵀe_y e raw P su t=(4,−5,4); il raw polarizzato misto sulle due direzioni normalizzate ha valore 5κ. Raw Q su t è zero. Sempre fra i margini, facendo (Z₁,r_u+ξy) si ottiene
`B=G+ξ²−5κ−ξ² (r₁₁+Δ)/(1+r₁₁)`, Δ=tr(r²)/2=−27, G=⟨u,w⟩. E `B=(u_bv_c+4d_u d_w) r₁₁+9d_u(1−sign)/b` per normale moltiplicazione sl₂ e le due valutazioni su r.

## B=0 o u,w dipendenti
Se u,w dipendenti, i duali triangolari sono entrambi diagonali e sign− (i valori su r devono essere opposti a scala). r₁₁=9/(2D), r₁₁²=−27 ⇒ r₁₂r₂₁=0. U,V sono entrambi proporzionali a n_D; le equazioni C795 di r₁₂,r₂₁ impongono U=V=0, dunque entrambe le offdiag zero. Nell'ultima identità B=0, i parametri κ,ξ sono razionali fissi perché p=0, sign−, e l'identità darebbe r₁₁ razionale, assurdo.

Ora u,w indipendenti. C803 implica n∉span(u,w). Se B=0, r=s r_u+t r_w. Il Gram sulle forme u,bw ha diagonale −3/2, fuori diagonale bG, e le valutazioni su r sono (9,−9), quindi tr(r²)=−54 impone eigenvalue antisimm. −3, ossia G=κ (vale anche se la parte simmetrica è radicale). Ponendo C=tr(r_u r_w r_n)≠0, le due identità miste sopra danno s C=U L, t C=V L. Ma N=−sV−tU=−2st C/L=0; quindi s o t zero. Nel caso t=0 si ha s=−6 e V=0. Il determinante del Gram di r_u,r_w,r_n (Gram degenerato sulle prime due, ⟨u,n⟩=0) dà C²=D²U² per l'identità traccia alternante su sl₂. Dunque L²=s²D²=−27, impossibile per L razionale (κ=1 o −1/2 da G=κ). Il caso s=0 è duale (t²d_w²=−27).

## B≠0
Usa base r_u,r_w,r. Le identità miste danno `r_n=C(U r_u+V r_w)+z r`, C=1−L/B. Da n(r)=0 segue `z=C(U−V/b)/6`. Le due definizioni di U,V col Gram cancellano i diagonali esattamente e danno `C(G−κ) U=−U, C(G−κ)V=−V`. U,V non entrambi zero (altrimenti C795 dá le offdiag zero, e n annulla u,w,r ⇒ n=0). Quindi
`B(1+G−κ)=L(G−κ)`. Inoltre `⟨n,n⟩=−2CUV`.

Se UV≠0, il primo margine dà 2C=1+1/ξ ⇒ κ=−1/3 (rot0) o −1/6 (rot1), B rispettivamente −4 o 2, come in C803. Le formule di u(r), w(r) e B riproducono Δ=3(8D²+9)/(4D²). Con D²=−3/4, questo vale −3, non −27. Se U=0, C795 dà r₁₂=0 e r₁₁=6 sign D (per w(r)=−9/b); se V=0, r₂₁=0 e r₁₁=−6D (per u(r)=9). Il precedente margine diventa `B=G−5κ+ξ²(1−r₁₁)`. Le due equazioni polinomiali in κ hanno gcd precisamente κ in ognuna delle otto carte (script allegato, il segno opposto di D è coniugazione). κ≠0, assurdo.

**Conclusione:** nell'ultima binaria Q interna accoppiata il centro deve avere A≠0,N≠0,ξZ≠0. Resta tale unico problema affine all'interno di tutta la firma p7 F2 split h_out=1, nessun rank22 globale.
