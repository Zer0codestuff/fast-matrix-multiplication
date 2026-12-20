# C803 · Binaria Q accoppiata affine: escluso N=0 con covariante interna dipendente

Contesto C801, normalizza A=1, a=1; scrivi `N=n(r), Z=1+r₁₁−(α+1)N`. Assumo N=0 e n∈span(u,w). Poiché u(r)=9/a, w(r)=−9/b, si deve avere `n=s(a u+b w)` con s≠0. Dunque `U=−a s(G−κ), V=−b s(G−κ), ⟨n,n⟩=2ab s²(G−κ)`, G=⟨u,w⟩. Se u,w sono dipendenti, i loro valori su r forzano a u+b w=0, impossibile per n≠0, quindi non ci sono Dubbi nella rappresentazione.

Z non può essere zero se ξ≠0 (C801). Se ξ=0 e uno U,V nonzero, Z=0 da C795 e almeno una offdiag r si annulla da (L₂,k) o (h,W₂) (C801), contraddicendo il cubico. Se ξ=0 e U=V=0, n dipendente impone G=κ, falso in entrambe le ξ=0 (rot0: κ=1/3,G=−1/3; rot1: κ=−1/3,G=−2/3). Dunque ξ≠0.

Se G=κ, U=V=0; C795 forza r₁₂=r₂₁=0 e sign−; κ=1,ξ=−2 (rot0) oppure κ=−1/2,ξ=−1/2 (rot1), ed entrambe hanno u_b v_c=0. Il cubico dà r₁₁²=−27 in base alla relazione 2 d_u r₁₁=9. D'altra parte in (Z₁,r_u+ξy) il raw singleton vale 5κ (il centro ha (4,−5,4)) e la traccia è G+ξ²(1−r₁₁), quindi r₁₁ è razionale, impossibile.

Se G≠κ, U,V nonzero. Da (L₂,k) ottieni `⟨n,n⟩=−(1+1/ξ)UV`, perciò `(G−κ)(ξ+1)+2ξ=0`, che impone (κ,ξ)=(-1/3,2) (rot0) o (-1/6,1/2) (rot1). Poni B=tr(r_u r_w r). Il prodotto (L₂,r_w+x) e il suo duale, entrambi con raw Q sul centro zero, danno
`(s a−U) B+ U(5κ−H_P⁻¹[2,1])=0` e dualmente con sb,V. Quindi B=−4 (rot0), B=2 (rot1). Sia Δ=r₁₁²+r₁₂r₂₁. Nell'ordine (Z₁,r_u+ξy), sottratto il raw P (5κ) e usato ξr₁₂=−ρ(1+r₁₁), lo scarto è
`G−5κ−B+ ξ²(1−Δ)/(1+r₁₁)`.
Segue Δ=2+r₁₁ (rot0) oppure Δ=−7−8r₁₁ (rot1). Il cubico indipendente dà Δ=−1/3+20/d_u².

Ora b=−2d_u²/κ, p=u_bv_c=((2 se rot0, −1 se rot1)+sign)κ−1, q=−2 sign κ. In tutte le quattro carte p≠0. Sostituisci
`r₁₁=(B−9d_u(1−sign)/b)/(p+q)`,
`r₁₂r₂₁=(9−2d_u r₁₁)(−9−2 sign d_u r₁₁)/(bp)`.
Le formule danno sempre Δ=3(8d_u²+9)/(4d_u²), quindi il cubico impone 76d_u²−159=0. La seconda formula per Δ impone rispettivamente (ordine 0+,0−,1+,1−):
`4d_u²−15=0; 26d_u²+9d_u−120=0; 13d_u²−15=0; 7d_u²−9d_u−15=0`.
Tutti e quattro i gcd univarianti con 76d_u²−159 sono 1 su Q; contraddizione anche su C.

**Stato:** nella binaria accoppiata affine, N=0 può restare soltanto con n,u,w indipendenti. N≠0 resta, così come la tripla raw3.
