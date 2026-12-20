# C809 · Ultima binaria affine: esclusi completamente ξ=0 e Z=0

Uso C801/C808 (A=1,m=2/3,a=1), `Z=1+r₁₁−(α+1)N`, `D=d_u=±(3/2)(2α+1), b=3/(2κ)`. Come prima `p=u_b v_c, q=4d_u d_w=−2 sign κ, G=⟨u,w⟩`. Per `Z=0` le equazioni C795/C801 danno subito impossibilità se ξ≠0. Resta considerare ξ=0 a κ=1/3 (rot0) o −1/3 (rot1).

## Z=0
Se N=0, r₁₁=−1 e tr(r²)=−54. Se U,V non entrambi zero, dalle equazioni delle due coppie L₂,k e h,W₂, almeno una tra r₁₂,r₂₁ è zero, contro r₁₂r₂₁=−28. Altrimenti n è ortogonale a u,w. Nel Gram degenere di rot0 questo implica n dipendente, già escluso a N=0 da C803; u,w dipendenti a ξ=0 sarebbero proporzionali nello stesso segno delle diagonali e non consentono u(r)=9,w(r)=−9/b. Nel Gram nondegenere di rot1, n≠0 e n(r)=0 implicano r∈span(u,w). Sulle forme normalizzate u,bw il Gram è [[−3/2,3],[3,−3/2]]; valutazioni (9,−9) danno tr(r²)=−36, non −54.

Se N≠0, le coppie L₂,k e h,W₂ impongono U,V,r₁₂,r₂₁ tutti nonzero; se p=0, una relazione u(r)=9 o bw(r)=−9 dà r₁₁²=−27 e quindi prodotto offdiag zero, impossibile. Posto R=r₁₁, il cubico tr(r²)=−54 impone `(9−2 D R)(−9−2 sign D R)=b p(−27−R²)`. Nella coppia (Z₁,W₁) la traccia residuale è
`G−5κ+9D(sign−1)/b−(q+p)R−cd α UV N`.
Dalle due relazioni marginali, `cd UV=α⁴N²/[(cd)² r₁₂r₂₁]`; usando N=(1+R)/(α+1) e `α⁵/[(α+1)³(cd)²]=3α+1` si ottiene
`[G−5κ+9D(sign−1)/b−(q+p)R](−27−R²)−(3α+1)(1+R)³=0`.
Il gcd con il primo polinomio è 1 in tutte le sei carte in Q(√−3); replay allegato.

## ξ=0 con Z nonzero
C795 forza U=V=0. L₂,k dà `⟨n,n⟩ Z=−(3α+1)N`. Nel rot0 il Gram degenere implica n∈span(u,w), e ⟨n,n⟩=0 forza N=0, già escluso. Nel rot1 κ=−1/3 il Gram nondegenere implica N≠0 e r_parallel nella span u,w ha norma −36 come sopra. Scrivi J=tr(r²), W=J+36. Poiché r−r_parallel=N r_n/⟨n,n⟩, si ha `NZ=−(3α+1)W`, mentre il cubico dà `N²Z=−(J+54)/(cd)`.
La stessa coppia (Z₁,W₁), ora U=V=0, impone
`R=(G−5κ+9D(sign−1)/b)/(q+p)`.
Le due relazioni u,w determinano il prodotto offdiag e danno J=−30 in tutte le quattro carte. Allora N=(J+54)/(cd(3α+1)W) è fissato; con Z=1+R−(α+1)N, il difetto NZ+(3α+1)W è nonzero in tutte le quattro (output).

Replay `fmm_binary_affine_zero_xi_or_Z_certificate.py`, output `C-FMM-809-proof.log`; solo gcd univarianti e 4 operazioni in campo quadratico. **Resta ξZ≠0**, N e indipendenza ancora da trattare (N=0, dipendente già escluso C803).
