# C-FMM-63 · Dieci azioni Klein interne fedeli e due altre lunghezze esatte

Riparto oltre il Klein specifico di Laderman (C62). Per un'azione interna fedele V4 su MM3 sopra ℂ, ciascun vertice offre una rappresentazione proiettiva di dimensione 3. Due generatori possono essere scalati a involuzioni; il loro commutatore scalare λ soddisfa λ²=1 (dalle involuzioni) e λ³=1 (determinante), quindi λ=1. Si diagonalizzano simultaneamente. Traslare tutti i caratteri di un vertice di una costante non cambia l'azione sul tensore trilineare o sui suoi termini semplici (il carattere aggiunto compare due volte). Perciò ogni vertice è di tipo:

- O=(0,0,0);
- M_a=(0,0,a) per a∈{1,2,3};
- T=(1,2,3).

A meno di permutazioni di vertici e automorfismi di V4, i casi fedeli sono esattamente **10**: OOT, OTT, TTT, OM T, MTT, O M_a M_b con a≠b, T M_a M_b sia a=b sia a≠b, M_a M_a M_b con a≠b e M_1 M_2 M_3 (Laderman). La fedeltà equivale a generare tutti i caratteri con le differenze interne ai vertici. `fmm_v4_other_actions.py` riconta i profili, le dimensioni, le proiezioni di grado e il rilassamento volumetrico locale.

## Due classi senza il problema delle cancellazioni

**OOT ha lunghezza equivariante esattamente 27.** Il grado del lato che si affaccia ai due O è 0; i soli tre pattern hanno rango 9 ciascuno, essendo (langle3,3,1angle) a permutazione vicina. Una taglia4 ne può toccare al più 3, una taglia2 al più 2 (un carattere nontriviale del sottogruppo stabilizzatore divide i tre distinti in classi di parità di taglia ≤2), una fissa al più1. Quindi la somma dei ranghi delle tre proiezioni ≤lunghezza complessiva: 27. La formula classica su coordinate, tutta fatta di termini fissi, raggiunge 27.

**O M_a M_b con a≠b ha lunghezza equivariante esattamente 26.** I quattro pattern hanno rango 11,6,6,3: il primo è (langle3,2,2angle), rango esatto 11 per [Hopcroft–Kerr, 1971](https://doi.org/10.1137/0120004) (rotazioni/trasposizioni dei tre modi), gli altri sono prodotti esterni. Una taglia2 fissa la parità di due etichette: visto che a,b indipendenti, almeno una coppia delle etichette viene distinta da qualunque stabilizzatore nontriviale. Perciò tocca al più due pattern; una taglia4 al più quattro, una fissa al più uno. La stessa somma dà 26. Si raggiunge concatenando una formula ottima per ciascun pattern: ogni suo termine, pur non essendo monomiale nelle coordinate **interne** del blocco, è fisso perché i tre fattori hanno gradi determinati a somma 0.

Questo porta a tre classi con minimo preciso (la terza è C62=23), non a una classificazione del rango non condizionato. Negli altri casi le orbite di taglia 2/4 possono toccare più pattern della loro cardinalità, quindi non basta la somma dei ranghi.

## Nuovo caso costruttivo: TTT

Con i quattro vertici tetraedrali (w_i∈{±1}^3) di prodotto dei segni +1, poni `m_(i,j)=w_i (w_j−w_i)^T/4`. La nota costruzione di [Moore–Russell, Matrix multiplication algorithms from group orbits](https://arxiv.org/abs/1612.01527) è

```
MM3 = I⊗I⊗I + Σ_(i,j,k distinct) m_(i,j)⊗m_(j,k)⊗m_(k,i).
```

Verificata esattamente nelle 729 coordinate dopo moltiplicazione per 64: per il Klein delle diagonali con segni di prodotto +1, il tensore è sei orbite di lunghezza4 + un fisso. Quindi upper 25 noto, diverso dalla firma Laderman e azione fedele distinta. Il pilot `fmm_v4_allT_orbit_seed.py` usa quell'identità come seed in 183 coordinate gradate; prova a sostituire una libera con un fisso (5 libere+2 fissi = 22), senza rivendicare gli approssimati.

Le due varianti SAT `fmm_v4_generic_sat_run.py`, `fmm_v4_generic_sat_support_run.py` permettono ora analisi su ogni azione. Nella variante a supporto si richiede che ogni coefficiente vero sia coperto, che gli spurii non abbiano contributi solitari e che una proiezione **diagonale** satura sia un'assegnazione ai propri monomi (unicità del tensore diagonale di rango minimo). I SAT non sono formule e i timeout non sono impossibilità.
