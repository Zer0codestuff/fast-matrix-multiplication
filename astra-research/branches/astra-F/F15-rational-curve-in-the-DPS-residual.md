# FMM-F15. Una curva razionale esatta nel residuo DPS 201, ma nessun punto intero su questa curva

Nel residuo intero 8×8×8 (dopo aver congelato i 32 prodotti interi di DPS 201, F08), la decomposizione nota a 16 termini non è isolata, neanche a meno dei riscalamenti dei termini e delle isotopie locali del residuo che partono dall'identità.

## Deformazione su Q

I 16 prodotti hanno rappresentazione primitiva A_i, B_i, C_i con peso 1/4; quindi lavoriamo su Σ A_i⊗B_i⊗C_i = 4R. Il Jacobiano esatto 512×384 ha rango 348 su Q. Il kernel ha dimensione 36, di cui 32 sono le due riscalature indipendenti di ciascuno dei 16 prodotti. Il calcolo separato dello stabilizzatore infinitesimo del tensore in GL(8)^3 ha dimensione 2 (le scalarità globali); le sue azioni sono già fra questi 32 gauge. Restano **quattro direzioni tangenti effettive**.

Per prolungare il punto, ogni coefficiente omogeneo si risolve usando il Jacobiano al punto iniziale, dopo avere scelto i parametri delle quattro direzioni tangenti e le colonne pivot per il complemento dipendente. Nessun coefficiente residuo nel cokernel è apparso nei primi ordini calcolati. Questo test formale a ordine finito da solo non implica esistenza di una famiglia per tutte le direzioni. Sul raggio (0,0,0,1) della carta, però, la ricostruzione di Padé delle 384 coordinate ha dato una parametrizzazione razionale **esatta**, verifica indipendente seguente. La derivata della curva nel punto noto è la quarta direzione genuina. Non si presume che la carta scelta trasformi qualsiasi raggio in una curva razionale.

## Identità simbolica e ostruzione intera sull'intera curva

Il verificatore separato accumula prodotti di polinomi in Q[t], usa un denominatore comune di grado 8 e confronta tutti i 512 coefficienti come polinomi numeratori (grado massimo 24 dopo moltiplicazione). Non è un test numerico né solo campionamento di parametri. Il prodotto di indice 1 ha, per esempio, la coordinata (A0,B1,C1) identicamente **1/4**; in totale si trovano 196 coordinate frazionarie costanti in 13 dei 16 distinti prodotti. Nessun punto in cui i singoli prodotti sono definiti è quindi una fattorizzazione intera. Il vincolo permane sotto riscalature che non cambiano il prodotto rank1 e a qualsiasi valore limite (anche infinito) in cui il prodotto individuale ha un limite finito. Non esclude cambi di decomposizione che mescolino i prodotti o punti in altre famiglie.

Con le immersioni intere di F08 e i 32 termini congelati, un campione a t=-2 del rango48 completo (778 coefficienti nonzero, denominatore comune 100) ha passato il verificatore C++ del progetto: 4.096 equazioni, zero violazioni, tre prove noncommutative. Non è un miglioramento del numero di moltiplicazioni o dei denominatori.

## Replay

```sh
python3 -B rank48-public/residual_exact_tangent.py
python3 -B rank48-public/residual_formal_chart.py 4x4x4_48_201 7
python3 -B rank48-public/residual_pade_curves.py 4x4x4_48_201 14 0,0,0,1
python3 -B rank48-public/verify_residual_rational_curve.py
./audit_user_fmm_verifier.run rank48-public/4x4x4_48_201_residual_verified_rational_curve_0_0_0_1_full_rank48_FMMQ1.txt.gz
```

Dati esatti: `*_residual_exact_tangent.json`, `*_residual_formal_chart.json`, `*_residual_verified_rational_curve_0_0_0_1.json` e `*_independent_verification.json`. Il rango48 intero resta aperto.
