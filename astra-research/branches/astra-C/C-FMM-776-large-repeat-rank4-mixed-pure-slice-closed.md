# C776 · Ultima carta P grande rank4: il misto non può appartenere alla slice pura n−P

Contesto residuo C773/C775 dopo W_P3: pura P rank4, rank S_Q=2, x=y=1, W_P∩R* retta, quattro P-active, un singolo misto, un singolo Q-only. n comune semisemplice normalize ±1; su D_s=R'⊕X⊕Y la slice ordinaria `S_n−S_P=β_{n−P}` è pura rank2. Il Q-only è già escluso dai suoi indici (C773). Qui **escludo che sia incluso il misto**.

## Conseguenze fisiche di un misto condiviso

I supporti sinistri/destri di β_{n−P} sono `A_-=(r₂₁*,x_-*)` e `B_-=(r₁₂*,y_-*)`. Il misto Q-active è puro esterno, quindi sarebbe una dyade puramente `x_-*⊗y_-*`. La slice Q di rango2 è β_Q pura reverse meno H_Q sul piano singleton X₁+Y₁. Poiché il supporto di tutte le a_Q su X e b_Q su Y è al più una retta ciascuno, le assi singleton sono esattamente quella x_- e y_- (la dyade mista appartiene a entrambe). Sono assi fisicamente corrispondenti. Sul 2×2 esterno locale −, la slice Q ha rango1 (l'altro asse dà una dyade reverse separata); dal misto puro, per totale rank2, tale correzione locale dev'essere **solo** forward X_-×Y_-. Ne segue che il Q-only è puro reverse Y_+×X_+, e la singleton H_Q sul piano − è fuori diagonale invertibile, con coefficiente reverse uguale al pairing fisico 1. (Questo segue anche sottraendo dal local+reverse una dyade forward pura, e imponendo che il resto abbia rank1.)

Sia k il generatore non-n di K su D_s e l quello di L. Per C639, `K∩(R+X)=Cn` e `L∩(R+Y)=Cn`: quindi k ha Y nonzero e l ha X nonzero. Dalle covarianti Q, il loro Y e X rispettivamente sono le rette y_- e x_-. La slice pura n−P annulla k a sinistra e l a destra, dunque k ha r₂₁=0 e x_-=0; l ha r₁₂=0 e y_-=0. Di conseguenza β_P(k,k)=β_P(l,l)=0: sulle componenti R' i due offdiag puri sono nilpotenti, e gli esterni x_+, y_- / x_-, y_+ sono ortogonali.

## Geometria del supporto raw

Su D_s il raw P è tout court il piano Fourier invertibile, e M(k),M(l) sono nonzero per il pairing fisico e `K∩Y=L∩X=0`. Le due norme zero li rendono **due rette Fourier pure**. Devono essere opposte: se fossero la stessa, i covarianti H(k,·) e H(·,l) sarebbero proporzionali (il pairing sui due Fourier ha solo le due offdiagonali). Risalendo alla fisica, questo darebbe k∥l in R' pure interno (i covarianti vivono rispettivamente in R'+Y*,R'+X*), contraddicendo il loro rapporto con le due ali e `K∩L=Cn`.

Nomina U,V i Fourier ruotati con k puro U e l puro V. Siccome H(k,X)=0, tutta X raw sta nella retta U; dualmente Y raw sta nella V. Quindi U∈A_phys=R'^*+X*, V∈B_phys=R'^*+Y*, con U|X e V|Y nonzero, e `H_P=ω U⊗V + ω² V⊗U` (ammette il coniugato). La prima dyade aggiorna all'interno dei supporti fisici; la seconda ha sinistra fuori A_phys (V ha componente Y) e destra fuori B_phys (U ha componente X). Ne segue

```
rank S_P = rank(β_P−ω U⊗V) +1 =4,
supp_L S_P = supp_L(β_P−ω U⊗V) ⊕ CV,
supp_R S_P = supp_R(β_P−ω U⊗V) ⊕ CU.
```

La prima parte è rango3. Poiché i supporti A_-,B_- della slice pura sono contenuti nei supporti ordinari P (Q-only non attivo su n−P da C773), e stanno già nei vecchi spazi A_phys,B_phys, sono inclusi nella prima parte. Identifica β_P sul proprio supporto rank4 con identità a blocchi 2+2 (autovalori di n sui ranghi). La riduzione `I−ω U⊗V` di rango3 ha supporto sinistro l'iperpiano ortogonale a V via pairing, e destro quello ortogonale a U. Il fatto che contengano A_-,B_- impone rispettivamente V e U **interamente sul settore +**, cioè `U|X∥x_+*` e `V|Y∥y_+*` (e i corrispondenti settori interni).

Dunque gli assi raw P spenti sono x_-, y_-. Ma il Q-only puro Y_+×X_+ li annulla, e tutte le P-attive annullano y_- a sinistra e x_- a destra (S_P ha riga e colonna nulle lì, perché β_P e H_P si annullano). Ne seguirebbe `K∩Y≠0` e `L∩X≠0`, contro C773. Contraddizione.

Ne resta solo la carta in cui **entrambi gli indici della slice pura n−P sono P-only**, non condivisi col singleton Q. Non è un lower bound globale rank22.
