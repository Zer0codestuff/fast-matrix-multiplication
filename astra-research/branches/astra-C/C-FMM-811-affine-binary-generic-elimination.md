# C811 · Binaria affine generica: eliminazione delle covarianti n e riduzione a due variabili di gauge

Dopo C810: A=1,N≠0,ξZ≠0. Per C795 e il peso C808, **U,V,r₁₂,r₂₁ sono tutti nonzero**: se U=0, r₁₂=0 e w(r)=−9/b forza r₁₁=6 sign D, dunque tr(r²)=−54, contro −54−cd N² Z; il duale per V. Inoltre
`B=G+ξ²−5κ−ξ²r₁₁−ξ² r₁₂r₂₁ (Z+αN)/Z²`
dal margine (Z₁,r_u+ξy) e equazioni C795. Il cubico e questa relazione non contengono le coordinate di n.

Nella carta u_b v_c=p≠0 e B≠0, poni K=(ξ−1)/ξ, `u_0=v_c r₁₂=(-9−2 sign D r₁₁)/b`, `v_0=u_b r₂₁=9−2D r₁₁`, `χ=1/(c v_c), ψ=1/(d u_b)`, χψ=1/(cdp). Allora
```
U=u_0 χ/(KZ), V=v_0 ψ/(KZ),
n_D=[pN+u_0 v_0(χ+ψ)/(KZ)]/(2B),
ℓ=u_b n₂₁=−V−2D n_D, q=v_c n₁₂=−U−2d_w n_D.
```
La formula è dalla valutazione N=tr(r_n r); il coefficiente che si divide è esattamente il determinante alternante B. La norma è `⟨n,n⟩=2n_D²+2ℓq/p=−(1+1/ξ)UV−(3α+1)N/Z`.

I due margini misti C810 ora non richiedono costruire r_n:
```
T_nwr=q r₁₁−q d_w v_0/p+ℓ d_w u_0/p−n_D u_0,
T_unr=ℓ r₁₁+q D v_0/p−n_D v_0−ℓ D u_0/p,
0=T_nwr+U(L−B)−N[d_w+cd(q−pU)χ],
0=T_unr+V(L−B)−N[D+cd(ℓ−pV)ψ].
```
Queste sono al più quadratiche in χ,ψ sulla curva parametrica (κ,r₁₁,N) definita dal cubico e dal margine Z₁/r_u+ξy. Si può usare un risultante esatto più piccolo, dopo togliere denominatori noti nonzero, o aggiungere il margine L₂/W₂. Le carte B=0 e p=0 sono ancora distinte.

Pilot numerico iniziale a m libero: le minime residualità apparentemente minuscole venivano soltanto da una degenerazione n≈10⁻²⁵ a peso m non consentito (D≈1.5). Nessuna soluzione, nessuna prova numerica. Pilot nuovo con D²=−3/4 in corso, script `fmm_binary_affine_center_numeric.py`.
