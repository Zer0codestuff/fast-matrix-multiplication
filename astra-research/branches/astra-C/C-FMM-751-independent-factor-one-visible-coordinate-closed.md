# C751 · Tipo II skew raw3: escluso il grado uno lungo asse visibile, incluse triplette con prodotto nullo

Sempre C733/C749: cubico raw nonzero `F=K XYZ` in coordinate indipendenti X=β,Y∥w,Z∥g₂₀, con asse esterno raw → direzione Y. Vale C739: righe H(Y,·),H(·,Y) proporzionali a X, H(Y,Y)=0, skew solo XY, e `3dτ=K(H_XY+H_YX)`, `2K²=9d² H_ZZ`, d=H_XY−H_YX≠0. Qui chiudo grado uno in Y e il caso esattamente un prodotto raw nullo (l'altro è necessariamente ∝XYZ, quindi grado uno).

## Un prodotto raw identicamente nullo

L'altra tripla è una permutazione di `(qY,rZ,pX)` con p,q,r≠0, per fattorizzazione di F. La tripla debole deve cancellare l'unica componente Z delle due righe H su Y. Se ha una sola forma superstite, H è zero; se ha entrambe attive su Y, H(Y,Y)≠0 (il blocco pieno dà zero); se non ne ha nessuna attiva, non può cancellare Z. Quindi ha due superstiti `(a,b,0)` in ordine ciclico, esattamente una che vede Y. Scambiando gli ordini (quindi ribaltando τ e d, senza alterare le identità fisiche) assumo che il blocco pieno cominci in ordine Y,Z,X e che a veda Y. Poiché il bilancio su Y impone `a(Y)=−λq`, la cancellazione della riga Z impone `b=rZ+hX`. Il bilancio completo dà `a=−(λp+h)X−λqY−(λ+1)rZ`. Dal vincolo skew XZ segue h=2p (il pieno contribuisce −Γ_f rp/3, il debole Γ_f r(h−p)/3). Allora `d=Γ_f p q`, `H_XY+H_YX=−d/3`, `τ=Γ_f p q r/3=K/3`. L'identità fisica del radicale darebbe `dK=−dK/3`, impossibile.

## Un fattore attivo per tripla, entrambi i prodotti nonnulli

Se una sola tripla avesse grado1 e l'altra 0, le due righe Y verrebbero soltanto dalla prima: forzerebbero ambedue le sue stazionarie a essere X e il coefficiente Y del cubico a essere X², non XZ. Perciò entrambe grado1. Ruota ognuna per mettere al primo posto la forma attiva. Le loro componenti su Y sono p e q=−λp dal bilancio. Indico le due forme stazionarie f come A₁,A₂, quelle g come B₁,B₂ nell'ordine ciclico successivo e precedente. Le righe H su Y impongono che le **coordinate Z corrispondenti coincidano**, diciamo z₁,z₂, e scrivo `Δ_i=A_i(X)−B_i(X)`.

Se i prodotti trasversi su Y=0 sono entrambi nulli, le forme mobili sono puramente pY e qY, e le stazionarie B_i=A_i+c_i X. Il bilancio trasverso impone che A₁+A₂ sia una forma puramente X, cioè z₂=−z₁. Di seguito si vede che z₂=−z₁ è impossibile. (Se solo uno dei due prodotti trasversi fosse zero, F|Y=0 non potrebbe essere zero.)

Il calcolo seguente vale a prescindere dal prodotto trasverso. Con c=Γ_f p/3, coefficiente Y del cubico e alternante raw danno rispettivamente

```
K=3c(z₁Δ₂+z₂Δ₁),    τ=c(z₁Δ₂−z₂Δ₁),
d=c(Δ₂−Δ₁),          H_XY+H_YX=c(Δ₁+Δ₂).
```

Il bilancio Z dice che il coefficiente in Z della prima forma g è `−λ z₀−(λ+1)(z₁+z₂)` se z₀ è quello della prima f. Quindi `H_ZZ=(2/3)[z₁z₂−(z₁+z₂)²]=−(2/3)(z₁²+z₁z₂+z₂²)` (si sommano i tre prodotti ciclici di ciascuna tripla in Z). Le due identità fisiche diventano

```
Δ₁Δ₂(z₁+z₂)=0,
3(z₁Δ₂+z₂Δ₁)²+(Δ₂−Δ₁)²(z₁²+z₁z₂+z₂²)=0.
```

Se z₂=−z₁, la seconda dice `4 z₁²(Δ₂−Δ₁)²=0`, contro K≠0. Quindi z₁+z₂≠0 e Δ₁Δ₂=0. Scambiando globalmente l'orientamento se necessario, Δ₁=0 e Δ₂≠0. L'annullamento del coefficiente YX² (perché F=KXYZ) dà A₁(X)Δ₂=0, quindi **A₁=B₁=z₁Z**. K≠0 impone z₁≠0 e la Gram-equazione `4z₁²+z₁z₂+z₂²=0` impone z₂≠0. Le forme A₂,B₂ sono quindi indipendenti, perché hanno la stessa componente Z nonzero e componenti X distinte.

Ora i prodotti trasversi sono entrambi nonnulli (il caso nullo aveva z₂=−z₁). F|Y=0, dopo eliminare la stazionaria comune Z, impone `Γ_f a₀ A₂+Γ_g b₀ B₂=0` per le parti trasverse delle mobili. Dalla fattorizzazione `a₀=h B₂,b₀=−λ h A₂`. I contributi delle mobili al bilancio su Z si cancellano, avendo A₂,B₂ medesimo coefficiente z₂. Resta `(Gamma_f+Gamma_g)(z₁+z₂)=0`, contro z₁+z₂≠0. Contraddizione.

Dunque non rimane né grado uno né tripla con prodotto raw nullo. Con C750, ogni tripla residua deve avere **tutte tre le forme attive sulla direzione Y**. Il cubico e le altre coordinate possono ancora avere zeri; le fusioni C734–C739 non hanno coperto tutte quelle carte. No lower bound globale rank22.
