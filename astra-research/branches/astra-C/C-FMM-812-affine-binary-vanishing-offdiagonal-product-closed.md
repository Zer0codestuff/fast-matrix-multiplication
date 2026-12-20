# C812 · Escluso prodotto p=u_bv_c=0 nell'ultimo residuo affine

Da C811 N,ξ,Z,U,V,r₁₂,r₂₁ sono tutti nonzero. Sotto p=0, le uniche carte sono sign−, (rot,κ,ξ)=(0,1,−2) o (1,−1/2,−1/2). Se uno u_b,v_c è zero, la relativa relazione centrale dà r₁₁=−6D, D²=−3/4, e l'altra impone la stessa gamba zero (r₁₂,r₂₁ nonzero). Quindi entrambi zero, B=0, duali r_u,r_w puramente diagonali con d_w=−D/b e D d_w=κ/2.

Definisci K=(ξ−1)/ξ, R=r₁₁=−6D, n_D coefficiente diagonale della covariante interna, x=d D n₁₂, y=c d_w n₂₁ e μ=x+y. Qui U=−2d_w n_D,V=−2D n_D, quindi n_D≠0. Dalle relazioni di C795 e N=tr(r_n r) si ottiene, per s=N/(2 n_D), `s=R−KZ μ`. Il cubico e r₁₁²=−27 danno `κK² Z=−s²`.

Somma i due ordini misti (L₂,r_w+x_S), (r_u+y_S,W₂) di C810 ora con N≠0. Dopo dividere rispettivamente per d_w,D, i termini tr(r_n r_w r) e tr(r_u r_n r) si cancellano. Resta `−4 n_D L−2N−N μ/(D d_w)=0`, ossia μ=−κ(1+L/s). Sostituzione:
`s²+(K+L)s−K R=0`.
Il margine (Z₁,r_u+ξy_S) di C811, B=0, G=κ e r₁₂r₂₁=−cdN²Z/2, impone
`−cdN²(Z+αN)/2 = Z(1−R−4κ/ξ²)`.
Sostituisci Z=−s²/(κ K²), N=(1+R−Z)/(α+1). I gcd univarianti dell'ultima espressione con il quadratico in s sono 1 in tutte le quattro carte (due orientazioni, due segni D). Replay `fmm_binary_affine_pzero_certificate.py`, output `C-FMM-812-proof.log`.

Restano p≠0 e o B=0 o B≠0 nella carta affine. Non un lower bound globale rank22.
