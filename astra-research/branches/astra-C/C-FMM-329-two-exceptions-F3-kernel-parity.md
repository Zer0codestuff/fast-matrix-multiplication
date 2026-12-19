> **RETTIFICA (C332):** il primo calcolo delle slice qui sotto omette i prodotti esterni r_{i3}s_{3i}. Perciò il bound su k e la conclusione di parità non sono dimostrati. Il teorema C332 usa le slice complete, copre anche c_i=0 e sostituisce questa pista.

# C-FMM-329 · Nel caso reale due eccezioni F split 3D, parità dei kernel e rapporto delle slice
 
Continuazione di C328. Per i kernel r,s delle cinque orbite ordinarie, le parti interne R=span(E12,E21) hanno traccia quadratica negativa. Coniugando diagonalmente nel piano P=P₁+P₂ e riscalando i generatori reali, si possono fissare r_R=(1,−1), s_R=(1,−k), k>0, purché le componenti siano espresse nell'ordine E12,E21. Le altre componenti sono rispettivamente in X,Y. Quindi
`H₁(r,s)=β_{P₁}(r,s)=−k`, `H₂(r,s)=β_{P₂}(r,s)=−1`.
 
Siano a,b le triple delle deviazioni della prima eccezione sui due vettori. Vivono nel piano euclideo somma zero; la formula quadratica dà ||a||²=6, ||b||²=6k. Sulla seconda eccezione i corrispondenti valori sono −U a,−V b con due permutazioni U,V (C328). Indicando con R la matrice di rotazione ciclica di 120° sul piano, si ha
`H₁=γ aᵀR b`, `H₂=γ aᵀUᵀ R V b`, γ=1/3.
Subito k∈[1/4,4] dalle due disuguaglianze di Cauchy.
 
**Se U,V hanno la stessa parità, necessariamente k=1.** Infatti le due trasformazioni R e UᵀRV sono entrambe rotazioni del gruppo ciclico di ordine3. Se uguali, H₁=H₂ e dunque k=1. Se distinte, la somma ha norma operatore 1; sommando H₁+H₂ segue k+1≤2√k, quindi k=1 e valore d'uguaglianza in Cauchy: a è proporzionale con segno negativo a (R+UᵀRV)b (le norme sono allora uguali). In particolare, per U=V entrambe dispari, R+UᵀRV=R+R⁻¹=−I, quindi a=b e le due eccezioni valutano identicamente su r e s.
 
Se le parità sono opposte, le trasformazioni sono una rotazione e una riflessione; il precedente argomento non impone k=1. Questi sono vincoli necessari sui kernel reali, non un'esclusione, e non si estendono per Cauchy al complesso.
