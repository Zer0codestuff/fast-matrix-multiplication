# C473 · Corda due assi: chiusa la normale K∩ker w e L∩ker w entrambe 2D

Rimane da C472 la normale K=L=R (interno 12,21), U₁=U₂=R (centrate interne), w esterno X+Y. Le quattro coppie ordinarie sono indipendenti e tutte le loro gambe sono esterne. Scrivi (c,e)=13,23 come base X, (d,f)=31,32 come base Y, w=u+v con u∈X,v∈Y. Sul blocco esterno,
`S₁=c⊗d−G₁ w²`, `S₂=e⊗f−G₂ w²`, `S_Q=d⊗c+f⊗e`.
La slice Q usa due coppie, entrambe Y×X.

## Entrambi G₁,G₂ nonzero

La combinazione `G₂S₁−G₁S₂` è di rango2 su X×Y, quindi usa esattamente due coppie, disgiunte da quelle di Q, con supporti X×Y. Tutte le ordinarie stanno così in (X×Y)+(Y×X). Ma S₁ contiene −G₁ u² su X×X e −G₁ v² su Y×Y, almeno uno nonzero se w è nonzero. Contraddizione. Se w=0 direttamente i due aggiornamenti sono assenti e vale il caso G=0 qui sotto.

## Solo G₁ nonzero, simmetricamente l'altro

S₂=e⊗f usa una coppia, oltre alle due di Q. Rimane una sola coppia l⊗r (nonzero a scala) alla slice S₁. Proietta S₁ su X×Y, X×X, Y×Y:
- Se u,v sono entrambi nonzero, le ultime due proiezioni impongono `l_X,r_X∥u` e `l_Y,r_Y∥v`, tutte nonzero. La proiezione X×Y esige `c⊗d∈span(e⊗f,u⊗v)`; poiché c⊗d e e⊗f hanno gambe disgiunte, la sola possibilità per la rank1 u⊗v è proporzionalità a c⊗d. Così w,l,r sono appoggiate soltanto a c,d.
- Se u=0,v≠0, Y×Y forza l_Y,r_Y∥v. X×Y usa la coppia residuale (la retta e⊗f non dà c⊗d), quindi l_X≠0; da X×X=0 segue r_X=0. Ancora `c⊗d∈span(e⊗f,l_X⊗v)`, dunque l_X∥c,v∥d. Tutte queste forme stanno in ⟨c,d⟩. Il duale copre v=0,u≠0.

Sul ciclo corretto 12,23,31, le nonordinarie mancano e=23 (sono sostenute da R e w), e la coppia residuale sostenuta in c,d non dà due posizioni consecutive. La coppia e⊗f non dà contributo (f assente), e quelle Q sono inverse. Contraddizione.

## G₁=G₂=0

Le ordinarie sono precisamente due coppie in Y×X e c⊗d,e⊗f, tutte invertite sul ciclo corretto. La cubica delle sole medie e dei cubi è multiplo w³, che ignora il solo arco interno del ciclo. Ciascuna tripla centrata con media lungo w ha sul D³ soltanto un termine in R³, termini con due gambe in R + una in w, ed eventualmente w³: la parte con una sola deviazione e due medie è zero (somma delle deviazioni zero). Ogni parte muore sul ciclo con un solo arco interno e due esterni. Ancora contraddizione.

Con C472, in questo assetto della corda fra due assi almeno un kernel ordinario ha **dimensione2 e non è annullato da w**: l'argomento precedente esclude che entrambe le intersezioni con ker w abbiano dimensione≥2. L'altro kernel può avere dimensione2 oppure 3. Nessun caso con due famiglie difettose sopravvive.
