# C798 · Binaria Q interna corrispondente: escluso centro invisibile con A=0, ξ≠0

Contesto C793/C795. Scrivi t=A P+r−N(ch+dk), N=n(r), Z=A+r₁₁−(α+1)N, α=γ, cd=−(2α+1); assumi A=0 e ξ≠0. Indico `r_u=d_u D+u_bE₁₂,r_w=d_w D+v_cE₂₁`, `G=⟨u,w⟩`, κ=1/(abm), sign definito da 2d_u d_w=−sign κ. Tanto per (L_P∩ker A_Q)×K_P quanto per L_P×(K_P∩ker B_Q), usa C795.

## N nonzero escluso dalla cubica del centro
Su t³ tutte le ordinarie spariscono (g delle P-only zero, a,b delle Q zero); raw P è zero da u(r)=w(r)=0. Il raw Q vale −(3α+1)N³, e la traccia fisica è 3cd N² r₁₁. Quindi N≠0 impone r₁₁=(α+1)N, ossia Z=0 (usa 3(α+1)(2α+1)=3α+1). Le due relazioni marginali C795 danno r₁₂=r₂₁=0 e poi u(r)=0 dà r₁₁=0, assurdo. Quindi N=0.

## N=0 e t=r puro interno
Da C795 r₁₁≠0 (altrimenti r=0), con u_b,v_c,U,V tutti nonzero e
`r₂₁/r₁₁=−2d_u/u_b, r₁₂/r₁₁=−2d_w/v_c, U/V=(d_w/d_u) (u_b d)/(v_c c)`.
Usa L₂ e W₂ analoghi a C793:
`L₂=k+c(r_n−U r_u+Vx)−c² N₀ h`, `W₂=h+d(r_n−V r_w+Uy)−d²N₀ k`,
`N₀=⟨n,n⟩+2UV`.
In (L₂,k) il raw è zero perché il centro è cieco. Il prodotto sul blocco fisico dà `c V r₁₂−c²N₀ r₁₁=0`, da cui
`⟨n,n⟩=−(1+1/ξ)UV`.

u,w indipendenti (ali triangolari opposte entrambe nonzero). Poiché r annulla u,w,n, r_n∈span(r_u,r_w). Se il Gram di u,w è nondegenere, r è indipendente dai due duali, e la traccia alternante tr(r_u r_w r) è nonzero. Nelle coppie (L₂,r_w+x) e (r_u+y,W₂), raw t è ancora zero e i prodotti esterni non contribuiscono su centro interno. Si ottiene `tr[(r_n−U r_u)r_w r]=tr[r_u(r_n−V r_w)r]=0`, quindi r_n=U r_u+V r_w. Allora ⟨n,n⟩=−2UV, incompatibile con la relazione precedente perché ξ≠1.

Se il Gram è degenere, r è nilpotente, cioè `u_bv_c=−4d_u d_w` e G=−2d_u d_w=sign κ. Ne segue che la somma Gram ha rango1 e `U/V=G/(2d_u²)=−d_w/d_u; ⟨n,n⟩/(UV)=−1/(2d_u d_w)=1/(sign κ)`. Dalla matrice H⁻¹ di C790, G=2κ−1 (rot0) oppure −κ−1 (rot1). Le sole possibilità sono (rot,sign,κ)=(0,+,1),(0,−,1/3),(1,+,−1/2); la seconda ha ξ=0 e non appartiene a questa nota. Le altre hanno rispettivamente ξ=−2 e −1/2 e violano `1/(sign κ)=−(1+1/ξ)`. Contraddizione.

**Stato:** ogni centro comune nonzero nella binaria accoppiata deve avere A≠0 oppure ξ=0. I due casi del Gram sono entrambi trattati; non si usa alcuna stima di rango sull'intera slice fuori dai margini.
