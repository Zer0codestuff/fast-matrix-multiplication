# C446 · Chiusura del residuo duale con cinque coppie indipendenti

Completa C440, con ipotesi d'indipendenza su entrambe le famiglie. Le rimanenti notazioni riguardano il solo profilo j=1. Normalizza r₁=ℓ₂=1 e usa le coordinate (h,x,y,e,f)=(h,r,ℓ,x₂,y₁), con u=rᵀℓ≠0, k=u+t₀ dove t₀ è il coefficiente che si sottrae di β_n. Denota il coefficiente della riusata di Q con q≠0 e U=⟨x+s h,y+t h⟩. Sul blocco del pencil A=β_P−t₀β_n−q y⊗x il pairing inverso, ristretto a U, è la matrice
`G=[[s²/2,st/2−1/q],[st/2+k,t²/2]]`.
Dal rango saturato 4=2+2, G è la matrice inversa di H sul piano U. La famiglia delle due R giace nei supporti, trovati annullando U col pairing A^{-1},
`R_L=⟨x−k e,h+(qs/2)y−(t/2)e⟩, R_R=⟨y−k f,h+(qt/2)x−(s/2)f⟩`.
Le altre tre coppie sono (a scala) `y⊗x`, `(u f−y)⊗(u e−x)`, `e⊗f`. La seconda è la coppia complementare nella decomposizione di β_Q; si verifica direttamente dall'identità Y×X. Infine il vero tensore su h,X,Y (argomenti in D) è `cyc(h⊗x⊗f)−cyc(h⊗e⊗y)` modulo un multiplo di `cyc(h⊗e⊗f)`: espandendo x₁=x−r₂e e y₂=y−ℓ₁f nell'accoppiamento h×(x₁⊗y₁−x₂⊗y₂) dà esattamente quell'unico termine supplementare, già coperto dalla coppia n.

## Due funzionali polinomiali esatti quando st≠0

Allarga l'ordinario alla somma di tutte le forme `cyc(g⊗l⊗r')` con g arbitrario e (l,r') dalle tre coppie fissate o dai quattro incroci tra le basi di R_L,R_R. Allarga l'eccezione a tutto (U³)^{C3}. I due funzionali salvati in `C-FMM-442-dual-triplet-cyclic-dual.json` e `C-FMM-443-dual-triplet-cyclic-kzero.json`, in coordinate h,x,y,e,f, annullano questi generatori. Il loro gap sulla vera differenza è rispettivamente `4kst` e, specializzando k=0, `4qstu(qst−2)`. Non ci sono denominatori nei funzionali. `fmm_dual_triplet_cyclic_certificate_audit.py` ricalcola tutte le valutazioni in QQ[u,k,q,s,t], incluse le otto triple da U e il bersaglio: 8 e 21 coordinate nonzero.

Se st e k sono nonzero il primo gap nonzero esclude. Quando k=0, si usa il vincolo esatto che H è l'accoppiamento ciclico centrato. In base di due deviazioni, a scala H ha matrice [[−1,1],[−2,−1]], dunque det(parte antisimmetrica)=3 det(parte simmetrica). Lo stesso rapporto vale per l'inverso e sotto congruenza (per inverse di 2×2, simmetrica e antisimmetrica subiscono entrambi il medesimo fattore sul determinante). In G a k=0 il vincolo equivale a qst=2/3. Quindi anche il secondo gap è nonzero, usando u,q≠0.

## Quando st=0

Per trasposizione assumo s=0. G è invertibile, e la voce (2,2) di H=G^{-1} è zero (il cofattore (1,1) di G è s²/2). Valuta la cubica diagonale su un vettore con h=x=e=f=0 e y=1. Esso annulla R_L, il lato destro di entrambe le coppie Q e il lato sinistro della coppia n. Dunque ogni ordinaria muore. La vera cubica tr(v³) è zero (v è in Y, compressione quadrato zero). Restano solo le tre deviazioni centrate; sul vettore in esame le loro valutazioni sono nonzero come tripletta (v dà coordinate (0,1) su U) e hanno somma zero. H(v,v)=0 impone somma dei quadrati zero; se anche il prodotto fosse zero le tre valutazioni sarebbero tutte zero. Dunque la cubica eccezionale è nonzero, contraddizione. Il duale τ=0 usa un vettore puro X.

**Conclusione:** nella normale nonsemisemplice C361 non può esistere una decomposizione con le cinque famiglie ordinarie entrambe indipendenti. Rimane esclusivamente che almeno uno dei kernel su D/⟨n⟩ sia nonzero. Non è conclusa l'intera tripla F duale.
