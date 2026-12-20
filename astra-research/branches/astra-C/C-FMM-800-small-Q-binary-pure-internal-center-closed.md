# C800 · Binaria Q interna corrispondente: escluso completamente il centro invisibile con A=0

C798+C799 riducono A=0 a rot0, ξ=0 (κ=1/3), con t=r nonzero nilpotente interno, r_n proporzionale a t e u(t)=w(t)=0. Quindi N=U=V=0, tutti i raw P,Q sono ciechi su t, le due Q-active annullano t su a,b, e tutte le tre P-only annullano g_i(t). Di seguito lavoro sulle **slice complete** di Mat₃, contando correttamente le due rotazioni P-only residue.

Sia α_i=a_i(t), β_i=b_i(t) per i tre P-only. Dalla slice P, `Σ α_i b_i=Σ β_i a_i=ν=tr(t·)` (nonzero), poiché il raw P è cieco a t e le Q-active annullano t. Da T(t,t,z)=0 (t²=0) si ha `Σα_iβ_i g_i=0`, e α·β=0. La slice completa
```
β_t = Σ_Q g_i(t) a_i⊗b_i + Σ_P α_i b_i⊗g_i + Σ_P β_i g_i⊗a_i.
```
Sulla restrizione L×K (kernel B di tutte, kernel A di tutte), sopravvive solo la prima somma. In basi L=(h,r_u+y), K=(k,r_w+x), la matrice di S_Q è I₂ e la slice β_t è diag(r₁₁,0): gli offdiag fisici sono zero; il secondo elemento diagonale è tr(r_u r_w r)=0 perché r∈span(r_u,r_w) nel Gram degenere di rango2, e se ru,rw sono dipendenti la loro traccia alternante è comunque zero. Le due Q-active danno coppie indipendenti in tali L,K (lo mostra la stessa I₂).

## Caso r₁₁≠0
Le due direzioni Q sono fissate dalla separazione spettrale I₂ / diag(r₁₁,0). Con `ℓ=k*−dv, q=h*−cv`, la contribuzione Q completa a β_t è `r₁₁ ℓ⊗q`: ℓ(h)q(k)=1 e le altre coordinate sul blocco sono zero, mentre la direzione opposta ha g(t)=0. Il residuo `M=β_t−r₁₁ℓ⊗q` ha rank4. Infatti, t ha rank1 con r₁₁,r₁₂,r₂₁ tutti nonzero; il puro X di ℓ è h* non allineato al puro X di β_t, e il puro Y di q è k* non allineato ai puri Y di β_t. Pertanto i supporti M sono esattamente supporti β_t più ℓ a sinistra/q a destra. La loro intersezione è di dimensione1: i componenti esterni sinistri sono tutti X, quelli destri tutti Y, e poiché le due covarianti esterne sinistre (risp. destre) sono indipendenti, i supporti puramente interni rimangono i due piani di β_t. Questi sono l'evaluazione della riga q_tᵗZ e della colonna Zp_t, per t=p_tq_tᵗ nel blocco 2×2, e si intersecano solo in ν.

Se α_iβ_i è identicamente zero, i due supporti sono disgiunti, e i tre slot danno al più rank3 nel residuo. Altrimenti `dim span(g_P)≤2` per la relazione da t²=0. Le due somme P hanno rango ≤2; per dare rank4 devono entrambe essere rank2 con supporti diretti su ambo i lati. Ma la prima ha supporto destro esattamente span(g_P), la seconda sinistro esattamente span(g_P). Questa dimensione2 non sta nell'intersezione di dimensione1, assurdo.

## Caso r₁₁=0
La restrizione L×K dice `g_{Q,1}(t)=g_{Q,2}(t)=0`. Dunque β_t è somma delle due rotazioni P. Se α_iβ_i non è identicamente zero, span(g_P) ha dimensione≤2; scrivi `g_i=g_*+s_i γ` (g_i(P)=1, anche se γ=0). Le due rotazioni danno
`M=ν⊗g_*+g_*⊗ν+b'⊗γ+γ⊗a'`. La sua parte skew è un solo wedge (b'−a')∧γ, rango ≤2. Ma t è multiplo nonzero di E₁₂ o E₂₁ e la parte skew di β_t ha rank4: per E₂₁ è `(z₁₁−z₂₂)∧z₁₂ + z₁₃∧z₃₂`. Contraddizione.

Resta α,β con supporti disgiunti e nonvuoti. Dato rank β_t=3, devono occupare tutti i tre slot, con taglie (1,2) o (2,1), e le tre dyadi risultanti sono indipendenti su ambo i lati. Nel caso |supp α|=1, il b dell'unico slot è multiplo di ν, e le due a degli slot β appartengono al **supporto destro fisico** della slice β_t, che è interno+Y (nessuna X). Tutte le tre P-only dunque muoiono su x³. Qui raw Q è cieco a x (h*=k*=v(x)=0) e a_Q(x)=0 (A_Q=span(y*,ℓ), U=0). La traccia fisica su x³ è zero, ma il singleton P ha F(x)=1,G(x)=0 e quindi tre valutazioni (2a/3,−a/3,−a/3), prodotto nonzero. Assurdo. Il caso |supp β|=1 è duale su y³ (B_Q cieco, singleton G(y)=1 e F(y)=0).

**Conclusione:** in tutto il residuo binario Q accoppiato, ogni centro comune nonzero deve avere A≠0. Resta tale caso affine, e la tripla raw3 Q interna C766. Nessun rank22 globale.
