# C-FMM-39 · Una guardia per convertire tipi Full↔Mid anche ammettendo sorgenti miste

Considera una restrizione lineare esatta con p Full, q Mid sorgente, f Full, g Mid bersaglio, di seconde lunghezze tutte eventualmente differenti b_j,b'_i. Tutte le prime lunghezze sono a≥2, d=a−1. Ogni bersaglio usa il medesimo A; le sorgenti possono applicarvi precodifiche lineari invertibili arbitrarie L_j. Sia S_F (risp. S_M) la somma delle lunghezze `b_j+d` sulle sorgenti Full (risp. Mid), e T_F,T_M le analoghe somme sui bersagli. Poni

```
Δ = S_F+S_M−T_F−T_M.
```

**Teorema.** Se `Δ<d`, ogni packing esatto si separa nei due tipi: il sottocircuito con le sole sorgenti Full già calcola i Full, il sottocircuito con le sole sorgenti Mid già calcola i Mid, con i rispettivi ingressi ristretti. In particolare `T_F≤S_F` e `T_M≤S_M`. Il bound di somma C02 da solo non imponeva queste due disuguaglianze separate. Al bordo Δ=0, nessun trasferimento di capacità fra tipi è possibile; invece splitting exact entro ciascun tipo, quando le lunghezze combaciano, è costruttivamente possibile.

## Prova

L'encoder E sui destri è iniettivo (concisione del bersaglio), il decoder D sulle uscite è suriettivo. L'eccesso di dimensioni d'uscita è `e_Y=Δ+(g−q)d`. Sia K il kernel di D e K_F il suo sottospazio proiettato sulle sole uscite delle sorgenti Full. Per A generica la fetta sorgente S_A ha kernel destro di dimensione qd; la sua immagine ha nelle componenti Full esattamente i multipli di L_i(A), e nelle componenti Mid tutta l'uscita. Quindi `dim(im S_A∩K)=e_Y−ρ`, dove ρ è il rango di riduzione di K_F modulo gli L_i(A). Poiché i g Mid bersaglio impongono kernel destro gd,

```
gd = dim ker(D S_A E)
   = dim ker(S_A E) + dim(im(S_A E) ∩ K)
   ≤ qd + e_Y − ρ = gd+Δ−ρ,
```

da cui ρ≤Δ. Le L_i sono invertibili e il lemma di filtrazione C37 dà `ρ≥min(d,dim K_F)`. Per Δ<d segue `dim K_F≤Δ` e la riduzione è iniettiva su K_F (alla fetta generica).

Ora, per x in un kernel di destra del bersaglio, la componente Full di S_A E x sia appartiene a K_F sia è multiplo componente per componente delle L_i(A). Il lemma impone che sia zero. Le fette Full sono iniettive, quindi il pezzo dell'encoder direzionato alle sorgenti Full annulla x. I kernel Mid al variare delle A generiche generano tutto l'ingresso Mid bersaglio: l'annullatore comune per ciascun blocco è l'intersezione degli spazi Full `A·P_b`, che è zero (C37, basta una matita non costante). Quindi E non manda alcun pezzo del destro dei Mid bersaglio alle sorgenti Full.

Ripeti la prova sul duale destro/uscita, che scambia Full e Mid (trasposizione e due inversioni di coefficienti). Ne segue che D non manda alcun pezzo dalle uscite Mid sorgente alle uscite Full bersaglio. Il blocco Mid→Mid si legge allora da E,D,S_A usando soltanto le sorgenti Mid; il Full→Full analogamente usando soltanto le sorgenti Full. Si possono azzerare le altre mappe incrociate senza manomettere questi sottocircuiti. C02 applicato due volte dà le due disuguaglianze separate.

## Quanto costa uno sbilancio quando la A è letteralmente comune

Supponi ora che tutte le sorgenti usino esattamente A (non basta invertibilità); poniamo `e=T_M−S_M>0`. L'encoder ristretto ai destri Mid è iniettivo; dopo proiezione sui soli ingressi Full sorgente il suo rango è almeno e, poiché tutti gli ingressi Mid sorgente insieme hanno dimensione S_M. Sia `W=span_(F(z)) K_F` e r il suo rango. Per qualunque x in un kernel Mid bersaglio, `A E_F(x)∈K_F`, quindi `E_F(x)∈W` per divisione della A comune. I kernel generano il destro Mid, quindi tutta la proiezione dell'encoder di quel destro cade in W. Scegli r componenti sulle quali W si proietta iniettivamente; la capacità delle loro sorgenti è al più la somma delle r maggiori seconde lunghezze b_j Full. Se r_* è il più piccolo numero con tale somma ≥e, r≥r_*≥1. Il lemma C36 con prima radice di rango r e altre d−1 indipendenti dà

```
ρ ≥ min(dim K_F, r+d−1).
```

Occorre un ulteriore passaggio: per e>0 la riduzione su K_F **non** è iniettiva alla fetta generica. Altrimenti E_F annullerebbe tutti i kernel Mid generici e quindi tutto il destro Mid, contraddicendo il suo rango ≥e. Pertanto rank ρ < dim K_F e dal precedente minimo segue `ρ≥d+r−1`. Concludiamo

```
T_M−S_M>0 ⇒ Δ≥d+r_*−1.
```

Il vincolo duale vale per T_F−S_F>0, usando le seconde lunghezze delle sorgenti Mid. In particolare il costo di orientazione aumenta se il trasferimento richiesto non entra in un solo prodotto sorgente. Questo è un vincolo sui packing lineari esatti con sinistro comune; non vale per l'estrazione in degenerazione o per cambi di primitive.

## Esempio esatto di splitting senza conversione quando Δ=0

Una Full sorgente di seconda lunghezza `B=Σ_j(b'_j+d)−d` realizza Full bersaglio con seconde lunghezze b'_j: concatena gli ingressi indipendenti a partire dagli offset `o_j=Σ_{k<j}(b'_k+d)`, lasciando d zeri tra blocchi. I prodotti `A B_j` occupano finestre disgiunte di lunghezza b'_j+d che riempiono l'uscita della sorgente; decoder per estrazione. La costruzione duale realizza da una Mid sorgente le Mid con le medesime condizioni, senza condividere i destri fra tipi. Quindi la barriera è trasferimento, non numero di blocchi.
