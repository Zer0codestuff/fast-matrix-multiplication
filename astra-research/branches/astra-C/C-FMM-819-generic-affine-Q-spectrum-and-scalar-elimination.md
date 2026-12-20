# C819 · Ultima carta binaria: gli autovalori delle due Q-active al centro affine sono necessariamente uguali

Contesto C811/C815: A=1 e A,N,p,B,ξ,Z,U,V tutti nonzero. Siano `ℓ=k*−dv, q=h*−cv`. Nelle basi L=(h,r_u+y), K=(k,r_w+x) (kernel di tutte le ordinarie b, rispettivamente a), la slice S_Q è I₂ e la slice t **al netto dei due raw** è
`diag(Z,W), W=G+B−5κ−N(c v_c+d u_b)`.
Qui la prima entrata fisica è 1+r₁₁, e il raw Q dà `α² N/(cd)=(α+1)N`. Gli offdiag sono zero (h moltiplicato a sinistra non vede rw+x, k a destra non vede ru+y; questi partner sono pure raw Q nulli). L'ultima entrata fisica è G+B−N(d u_b+c v_c), il raw singleton è 5κ. Nessuna P-only rimane in questo blocco, perché b/a annullano i due lati e g(t)=0.

Se Z≠W, le due Q-active sono gli autoproiettori di questa matrice rispetto a I₂; quindi le loro dyadi complete devono essere precisamente multipli di ℓ⊗q e y*⊗x* (restrizioni invertibili sui supporti Q). Ma la matrice inversa della parte Q di S_P, in basi colonne (y*,ℓ) e righe (x*,q), ha fuori diagonale nonzero. Infatti si può leggere da `S_P(·,z)=Y y*+L ℓ` con z∈L_P: z_k=−(d/c)L, q_P=−Y+d V L, z_x=ξ q_P+c z_k V; inoltre `q(z)=−c[(1/d+cN₀)z_k+(ξ−1)U q_P]`. Ne segue
```
(x*(z),q(z))ᵗ =
[[-ξ, d(ξ−1)V],
 [ c(ξ−1)U, 1+cd(N₀−(ξ−1)UV)]] (Y,L)ᵗ .
```
Poiché U,V,ξ−1 nonzero, contrario alla diagonalità richiesta. Dunque **W=Z**, e g_i(t)=Z g_i(Q) per ciascuna Q-active. Questo è indipendente dai due pesi P/Q individuali.

## Eliminazione scalare
In C811 chiami χ=1/(c v_c), ψ=1/(d u_b), `C₀=χψ=1/(cdp)`. Da W=Z si sa già la somma
`S=χ+ψ=(G+B−5κ−Z)/(cd p N)` senza biforcazione. Le formule per n_D e norma riducono i due margini misti a due righe lineari in χ,ψ dopo sostituire χ²=Sχ−C₀, ψ²=Sψ−C₀; il margine di norma è già lineare con S fissato. Ognuna è di forma J_i χ+K_i=0 dopo ψ=S−χ. Quindi i determinanti J_i K_j−J_j K_i sono zero e `C₀J_i²+SJ_iK_i+K_i²=0` (anche se J_i=0); non si divide in queste prove. Il margine L₂,W₂ dà un altro scalare, lineare in S dopo usare `N₀=(1−1/ξ)UV−(3α+1)N/Z`.

Infine il cubico è **lineare in κ**. Con `A_c=2(r₁₁²+27)+cd N² Z, W_c=(4/3)(9−2D r₁₁)(−9−2 sign D r₁₁)`, ponendo p=P_c κ−1, dà `κ=A_c/(P_c A_c+W_c)`. Denominatore e numeratore nonzero: W_c≠0 da r₁₂r₂₁p≠0. Resta dunque un sistema esatto di polinomi in **sole due variabili r₁₁,N** per ciascuna delle otto carte finite, più saturazioni esplicite. Lo script `fmm_binary_affine_generic_Q_aligned_scalar.py` lo genera; i replay modulari sono soltanto un test per cercare un certificato exact e **non** una chiusura già acquisita.
