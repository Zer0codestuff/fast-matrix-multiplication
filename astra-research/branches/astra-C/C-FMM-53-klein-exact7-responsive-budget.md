# C-FMM-53 · Il blocco Strassen minimo esclude anche due orbite libere attive

Sotto la gradazione Klein, assumi una decomposizione ipotetica a 22 termini in cui tutti gli u=2,3,4,5 semi liberi proiettano non nulli al grado0 e ci sono precisamente sette proiettati non nulli al grado0. Allora è **impossibile**. Completa C52 includendo u=2, con un audit esatto delle risorse dei canali piccoli; non esclude configurazioni con >7 proiettati o qualche libera spenta al grado0.

## Rilassamento per ogni carattere nonzero

I sette proiettati sono i fattori Strassen per de Groote. Per un grado a, sia S l'insieme dei r=u+j_a attivi con proiezione grado0, composti da tutte le libere e le coppie del carattere a. Sia h il numero di contributi off-0 alla pura vera, z1,z2 ai due zeri puri, c al misto di rango2. Se K⊂S è il sottoinsieme dei k semi scalari a non nulli, k≥max(0,2−c). La prima equazione nulla impone che `Σ_(s∈K) A_s⊗(z_s y_s)` sia una matrice di rango al più z1. Per rank-nullity, lo span degli y_s sullo stesso K ha dimensione al più `min(2,z1+k−rank A_K)` (z_s nonzero). Simmetricamente gli x_s hanno dimensione al più `min(2,z2+k−rank B_K)`. Pertanto necessità esatta:

```
4 ≤ h + r−k + min(k, min(2,z1+k−rank A_K) min(2,z2+k−rank B_K)).
```

Per ogni S e per ogni grado, enumera tutti i K possibili e tieni i profili di aggiunte (h,z1,z2,c) minimi che passano almeno uno dei K. Le colonne sono liste intere Strassen e i ranghi vengono contati esattamente. Le scelte di K fra i tre gradi restano indipendenti: si tratta di un *rilassamento*.

## Copertura delle aggiunte

Sono 12 pattern responsivi in totale. Un off-0 fisso ne compra uno, un off-0 di taglia2 compra al più tre. I soli acquisti con risparmio rispetto a pagare i pezzi a uno a uno sono i nove coset nonzero che coprono **tutti e tre** i loro pattern responsivi comprati. Un off-0 di taglia2 il cui coset contiene (0,0,0) ma ha una componente spenta può coprirne al massimo due. Per una domanda intera R, il costo rilassato minimo è quindi `Σ R − (numero massimo di triple coset impacchettabili in R)`: basta enumerare ricorsivamente le triple che entrano e decrementare i tre contatori. Ignorare gli altri pattern e non imporre esistenza dei coefficienti rende questo un limite **inferiore** al costo effettivo.

Per u=2 e ℓ=0,...,5 (numero di coppie attive a grado0), tutti gli insiemi Strassen assegnati danno un costo minimo almeno `11−ℓ`, contro budget `9−ℓ`; il divario è **almeno due termini** in tutti i casi. Analogamente u=3 richiede ≥8−ℓ contro 6−ℓ; per u=4 tutti risultano fuori budget (il caso particolare C49 dà più interpretabilità); u=5 richiede almeno 3 termini off-0 contro 0. Nessun profilo minimale rientra tra i 22.

Riproduzione esatta `python3 fmm_v4_responsive_relax.py` con SymPy. Output e assegnazioni minimizzanti `C-FMM-53-v4-exact7-responsive-relax-result.json`. Per orientare una ricerca costruttiva nel Klein a 22, o lasciare almeno una libera spenta al grado0, oppure usare almeno 8 proiettati là; il grado0 esattamente Strassen con tutte libere attive è chiuso.
