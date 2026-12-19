# C384 · p6+4, chiusura del nodo cubico ripetuto dalla stessa eccezione binaria

In C375–C383 è escluso rank H=3 o m∥w. Qui (S=langle w,mangle) è 2D e rank H≤2. Riprendendo (H=v⊗w+w⊗u+w⊗w+κm⊗m) con κ≠0, se entrambi u,v sono fuori S, le due basi (v,w,m),(u,w,m) danno rango3, impossibile. Per dualità prendi (v=a w+b m∈S). Allora
`H=w⊗(u+(a+1)w)+m⊗(b w+κm).`
Poni (ell=bw+κm
e0), nonproporzionale a w. Se u è fuori S, H rank2, il supporto sinistro è S, quello destro (U_R=langle u+(a+1)w,ellangle). Se u∈S, i due supporti sono dentro S e coincidono con S nel caso rank2.

Le ordinarie sono indipendenti (C375). Si ha (A=β₁−Q₂−Q₃=H+R₁), rank A=2+j. Al più j=1. In seguito si usano le due vere voci incrociate 23⊗31 e 13⊗32 nelle slice con primo argomento E12/E21 e ultimi due esterni, proiettate su (X×Y=langle13,23angle×langle31,32angle) modulo la diagonale. Le ordinarie dei gruppi 2/3 non contribuiscono a tali voci (C351).

## rank H=1
Allora u∈S e j=0. I supporti di H stanno in O₁,I₁ per saturazione, due rette disgiunte che quindi generano S. Tutte le forme nonordinarie su D stanno nella stella 1 e non vedono i cicli con un arco fuori stella. R₁ è in O₁×I₁, verso sbagliato sul ciclo valido. Contraddizione. Rank H=0 impossibile per rank A≥2.

## rank H=2, j=1
Scambia 2 e 3 per Q₂ rank1. Dalla saturazione, H e R₁ stanno in (A_L×A_R=(O₁+⟨l₂⟩)×(I₁+⟨r₂⟩)). Se u∈S, i supporti comuni S sono dentro l'intersezione dei due, quindi S interno (12,21), con l₂ pure21 e r₂ pure12. Tutte le nonordinarie sono interne e R₁ ha proiezione X×Y uguale alla diagonale 13⊗31; quando il primo argomento occupa una sua gamba traceless l'altro fattore finisce nel lato opposto (X in colonna o Y in riga). Contraddizione.

Se u∉S, (ell∈A_L∩A_R) fa sì che l₂ sia pura21 oppure r₂ pura12 (C383). Tutte le forme v,w,m sono in A_L, e quindi non hanno parte in Y. Se l₂ pura21, le componenti esterne X di v,w,m e della prima gamba di R₁ sono solo in ⟨13⟩. I cubi ripetuti non possono contribuire nel blocco X×Y (m,w non vedono Y), e l'unico modo che può contribuire dall'eccezione dà la coppia w⊗u (u deve occupare la colonna Y): riga 13. R₁ ha destra in A_R, priva di parte in X, e la sua sinistra è priva di parte in Y, dunque non ci sono effetti da primo argomento nelle gambe traceless. Manca la voce 23⊗31. Se r₂ pura12, A_R ha esterno Y soltanto in ⟨31⟩, e (u+(a+1)w∈A_R) impone u_Y⊂⟨31⟩ (w non vede Y). Tutti i contributi nonordinari e R₁ nel blocco sono quindi solo in colonna 31. Manca 13⊗32.

## rank H=2, j=0
Ora d_L+d_R≤1 per le dimensioni in cui H esce da O₁,I₁. Se u∈S, i supporti comuni S di dimensione2, essendo O₁∩I₁=0, avrebbero d_L+d_R≥2. Quindi u∉S.

- Se il supporto sinistro è contenuto in O₁, allora S=O₁. Il supporto destro contiene ℓ∈O₁ ed esce da I₁ di una sola dimensione; (u+(a+1)w∈I₁+⟨ell⟩), quindi u∈O₁+I₁. I supporti di R₁ sono in O₁ e (I₁+⟨ell⟩). Tutte le nonordinarie hanno solo esterno 13/31, dunque nessuna voce incrociata. R₁ nella slice E21 non può avere il primo argomento nella gamba sinistra (O₁ non vede E21); se occupa la destra, la gamba sinistra finisce nella colonna Y, dove muore. Resta la diagonale dalla forma centrale, e manca 13⊗32.
- Se invece il supporto destro è contenuto in I₁, (ell∈S∩I₁) nonzero e S esce da O₁ di al più una dimensione. Quindi S è somma della retta ℓ e di una retta in O₁, e (u∈I₁+S). Ancora tutte le forme nonordinarie hanno solo esterno 13/31. R₁ ha destra in I₁ e sinistra nella stella 1; nella slice E12 la gamba destra non vede E12, e se il primo argomento occupa la sinistra l'altra traceless finisce nella riga X, dove muore. Manca 23⊗31.

Combina con C375+C383. Per p6+4, unica eccezione binaria e tutti i veri attivi rimane **soltanto** F diagonale con il nodo ripetuto *diverso* da quello dell'eccezione. C351, C357 e C359 coprono le altre configurazioni.
