# F846. A colon-ideal trick does not yet make opposite pure jets

Private negative test for one nonuniform graph architecture, not an exclusion of general opposite jets. F845 rules out uniform graphs in the enhanced projected-center compactification. C1021 provides a correct surviving nonuniform same-axis model. This checks an attempted opposite-axis extension where a delayed divisibility equation enlarges one curvilinear generator via a colon ideal.

In S=k[[x,y,ε]], put ℓ=x⁴+εy⁴, h=ε^j x y P−ℓ d with h_0=x⁴y⁴ (j≥0, P,d regular). Suppose h is coprime to ε, and ℓ and h, and ℓ and x y P, have no common associated branch in the needed cancellations (it suffices that they are relatively prime in the factorial total ring). Use graph ε^k D/h, k>=1, with

    D = [ ℓ                ε^(j+1) x P
          ε^(j+1) y P      ε^(j+2) P d ].

Then det D=−ε^(j+2) P h, so over S/h the second congruence follows from the first using ℓ regular there. For the left projection write (u,v). Its equation is ℓu+ε^(j+1)xPv=ht. Mod ℓ cancellation gives εv=y t. Since ε is regular modulo (ℓ,y), v=y s+ℓ q, t=ε s+ℓ r. Therefore u=−εds+hr−ε^(j+1)xPq, and reduction is exactly (h_0)⊕(y,x⁴).

For the transpose graph the congruence is εv=x t modulo ℓ. One now has (x):ε=(x,y⁴) modulo ℓ, so v=x s+y⁴ q+ℓ e, and t=ε s−x³q+ℓ r. Crucially this does NOT produce separated (h_0)⊕(x,y⁴). Substitution into the equation for u gives

    u = −ε d s + (x³ d−ε^j yP) q + h r − ε^(j+1)yP e .

Here x(x³d−ε^j yP)≡−h_0 mod ε, for every j≥0. Hence in the special reduction u has the unavoidable mixed term −(h_0/x)q, not a multiple of h_0. In particular (h_0,0) is minus x times the mixed generator plus y⁴ times (0,x), so the reduced projected module is free on just (0,x) and (−h_0/x,y⁴), rather than having the required three minimal generators. The full graph transverse coordinates reduce to zero in this chart, so they cannot repair the minimal-generator loss. This shows why merely computing the two colon ideal projections can be misleading.

Separately, in the actual F804 native spectral identity B_22,1 Δ_0−Δ_0 B_11,1=0 modulo g, the major entry ℓ_0 can be nonuniform and still force λ_R=λ_L. If its vanishing order on either generic ruling is s<=1, then the difference vanishes to order at least 4−s>=3 along that entire ruling, impossible for a nonzero global O_D(2,2) section. Thus a nonzero first-order displacement difference needs ℓ_0 divisible by both x² and y², even if it is not uniform. This is a scope extension of the degree argument only, not a full constraint on higher pole terms.
