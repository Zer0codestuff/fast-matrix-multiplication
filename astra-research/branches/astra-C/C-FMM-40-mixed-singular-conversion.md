# C-FMM-40 · Misurare la conversione Full→Mid anche con precodifiche singolari

Stesse definizioni b_j,d,S_F,S_M,T_F,T_M,Δ di C39; ammetti ora mappe sinistre L_i lineari **non nulle arbitrarie**, incluse le singolari. Sui soli Full sorgente, poni h_i=grado del gcd omogeneo di im L_i, H_F=Σh_i. Se un h_i=d, allora Δ≥H_F≥d (si spreca già l'intero grado solo togliendo il fattore fisso). Altrimenti, poni

```
k_F = max_(i Full sorgente) ceil((b_i+d−h_i)/(d−h_i)),
e = max(0, T_M−S_M),
ell = max(0, Σ_(i Mid bersaglio)b'_i − Σ_(i Mid sorgente)b_i),
e_bar = max(e, ell+d se ell>0 altrimenti 0),
n_max = max_(i Mid bersaglio) (b'_i+d).
```

Per una conversione `e_bar>0` servono almeno una sorgente Full e un bersaglio Mid. Si ha la guardia

```
κ = min(e_bar, d+ceil(e_bar/n_max)−1)
Δ ≥ H_F + ceil(κ/(k_F−1)).
```

Il vincolo duale vale per Mid→Full scambiando i tipi ed usando i fattori fissi delle Mid. In particolare, per Δ=0 la separazione C39 vale **anche con tutte le precodifiche singolari ammesse**. Quando il numero di blocchi Mid non aumenta e c'è un trasferimento positivo di budget, già ell>0, dunque κ≥d. Nel regime bilanciato con b_i≤5d/3 sui Full, C38 implica Δ≥ceil(d/2) indipendentemente da quanto piccolo sia il trasferimento positivo, purché ell>0.

## Rango dell'encoder incrociato

Sia V lo spazio riga di E_F ristretto al destro Mid bersaglio, e e'=dim V. Per iniettività dell'encoder, e'≥T_M−S_M. C'è una seconda stima: l'annullatore della mappa da uscite Mid sorgente a uscite Mid bersaglio ha dimensione almeno ell. Per un sottospazio di ell funzionali di uscita Mid, trasponi le fette e considera lo span dei loro prodotti per tutte le A di grado d. Tale span ha dimensione almeno ell+d quando ell>0: filtrazione per blocco Mid, proiezioni di dimensioni v_i con Σv_i=ell, e ciascuna non nulla genera almeno v_i+d gradi distinti moltiplicandola per tutti i monomi fra 0 e d. Le immagini da blocchi successivi non cancellano i primi blocchi; quindi si sommano le dimensioni. Tutti questi vettori sul destro devono fattorizzarsi per E_F (per la scelta dell'annullatore), da cui e'≥ell+d. Ne segue e'≥e_bar.

Per A generica, il rango di E_F sui kernel destri Mid è il rango di V modulo l'annullatore di tali kernel. Per trasposizione questo è proprio ridurre ogni componente di V modulo A. La prima radice generica ha rango su V almeno ceil(e'/n_max): un rango r su F(z) si proietta iniettivamente su r componenti, ciascuna di lunghezza ≤n_max. Le d−1 radici generiche ulteriori aggiungono almeno uno fino a saturazione (C36). Quindi alla fetta generica almeno κ dimensioni del kernel Mid vengono mandate alle sorgenti Full.

## Rango del decoder sulle sorgenti incrociate

Rimuovi linearmente i gcd fissi dalle sole uscite Full sorgente (i Mid restano inalterati). Il kernel del decoder ha dimensione e_Y−H_F=Δ−H_F+(g−q)d. Come nella prova C39, sia K_F la proiezione sui Full e ρ il rango della riduzione modulo i loro fattori mobili. Dim(ker D ∩ im S_A)=e_Y−H_F−ρ, quindi il confronto dei kernel generici dà ρ≤Δ−H_F; in particolare Δ≥H_F. Sia δ_F=dim K_F. Per ciascun destro Mid che cade nel kernel del bersaglio, la componente Full del prodotto sorgente sta in K_F ed è divisibile per tutti i fattori mobili. Le fette Full sono iniettive, perciò la dimensione di questo sottospazio divisibile è almeno κ e δ_F−ρ≥κ. Per il lemma C38 con filtrazione, ρ≥δ_F/k_F. Combinando si ottiene il risultato.

Per Δ=0, ogni h_i dei Full è zero; i Full hanno quindi grado mobile d (analogo duale per Mid). Il rango di riduzione ρ è zero, e il lemma C38 allora impone K_F=0; dualmente si ha proiezione zero sulle Mid nel kernel duale. L'argomento C39 separa i lati esattamente. Se non ci sono entrambe le classi, la mancanza di conversione di questa dimostrazione è immediata dal lato corrispondente.
