# C440 · F duale, λ(n)=0: normale per le cinque coppie indipendenti

Nel residuo C361, lavora su D/⟨n⟩ con covettori h,x₁,x₂,y₁,y₂. H=H₀ ciclico centrato ha rango2 con supporto comune U; tre slice S_P=β_P−H, β_Q=y₁⊗x₁+y₂⊗x₂, β_n=x₂⊗y₁. Pongo β_P=2h²+x₁⊗y₁+x₂⊗y₂. Qui assumo che entrambe le cinque gambe ordinarie siano indipendenti; restano da giustificare, o trattare separatamente, le famiglie dipendenti. Le due coppie di β_Q e la coppia β_n sono disgiunte dai loro supporti. Le due rimanenti devono essere attive su S_P, altrimenti non sarebbero ordinarie nonzero. Denota il loro contributo R rank2, e Q il contributo di j coppie di β_Q riusate su S_P. Con t uguale al coefficiente della coppia β_n (anche zero),
`A=β_P−t β_n−Q=H+R`.
Il rango di A è 3+j perché i blocchi Q e β_P−tβ_n hanno i lati separati e x₂⊗y₁ non cambia il rango del blocco h,X×h,Y. Perciò j≤1, dato rank(H)+rank(R)=4.

## j=0: impossibile

Sylvester impone d_L+d_R≤1, dove d_L,d_R sono le dimensioni in cui U esce da ⟨h,X⟩,⟨h,Y⟩. Quindi U giace in uno, e contiene la retta d'intersezione h. Per trasposizione assumo U⊂⟨h,X⟩. Le due colonne Y di A−H=R restano immutate e generano X (blocco invertibile), da cui il supporto sinistro di R è tutto X e manca h. Ma la coppia β_n ha sinistra x₂∈X e le due di β_Q sinistre Y: la famiglia di cinque gambe non raggiunge dim5, contraddizione. Il duale usa le colonne.

## j=1: condizioni necessarie verificabili

Scrivi Q=qℓ⊗r con q≠0, ℓ∈Y, r∈X. I supporti di A sono `(⟨h,X,ℓ⟩,⟨h,Y,r⟩)`. La saturazione rank4=2+2 colloca U nel comune T=⟨h,ℓ,r⟩; i supporti di R sono complementi incrociati di U rispetto al pairing inverso di A. In coordinate (h,X,ℓ) a sinistra e (h,Y,r) a destra, A ha blocchi (2,I−t e₂e₁^T,−q). Per u=α h+ηℓ+ξr∈U,
`A^{-1}(u,x₂)=η ℓ₂`, `A^{-1}(u,ℓ)=−ξ/q`.
Infatti (I−t e₂e₁^T)^{-1} e₂=e₂. Le cinque sinistre indipendenti richiedono che il supporto sinistro di R sia disgiunto da ⟨x₂,ℓ⟩: entrambe sono già nelle gambe delle altre tre coppie, e questo piano è l'intersezione del loro span con A_L. Dunque la mappa (ηℓ₂,−ξ/q) su U dev'essere invertibile. In particolare ℓ₂≠0 e U non contiene h. Dualmente r₁≠0 (e₁^T (I−t e₂e₁^T)^{-1}=e₁^T). Quindi necessariamente
`U=span(r+σ h, ℓ+τ h),    r₁ ℓ₂ ≠0`.
La norma di completamento della coppia di β_Q implica inoltre rᵀℓ≠0 (le coppie di una decomposizione di rango2 dell'identità hanno pairing inverso nonzero). Questa è una normale necessaria, non un'esclusione del caso j=1.
