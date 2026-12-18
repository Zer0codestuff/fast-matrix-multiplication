# C-FMM-17. Ponte al bordo 5→4: abbassa la famiglia LITA primaria di un prodotto

Partendo dalla restrizione pari primaria verificata in `fmm/primary.md`, si sostituiscono cinque prodotti di un unico blocco di bordo con quattro. Questo porta universalmente il conteggio per `(N−2,N,N)` a **`R−16d−2`** per `N=2d`, `d≥4`, `R=N³/3+3N²+17N/3+4`. L'identità locale vale sulle condizioni della primaria; **non** afferma che ogni piccola istanza sia migliore di tutti i cataloghi. Due ulteriori formati più tagliati si possono modificare dopo il loro replay, ma non ne discende automaticamente una formula infinita per tre tagli.

## Identità esplicita, senza inversione o ricerca

Usiamo esattamente i nomi locali, già dopo lo shift della quarta coordinata, della funzione `_boundary_edges` nella LITA pari fissata da `fmm/primary.md`: `a,b,c,ap,bp,cp,dp,r,tail,line,u,g,k,a0,d0`. Il blocco è quello del vertice tagliato (indice 2 nello schema standard). Mettiamo un pedice A, B, C indicando la matrice su cui una forma viene valutata. Scriviamo i prodotti nell'ordine trilineare **(C,A,B)**, permutazione ciclica di quello sorgente.

Sulla gamba A le condizioni `S_rs=P_rs=Q_rs=0` danno, nelle coordinate già traslate, `a_A=b_A=c_A=0`. Il pivot `p_sr=0` dà `bp_A=g_A`, e il secondo taglio dà `u_A=0`. Definiamo

```
L = line_A,    P = (cp−g)_A,    Q = (dp+g)_A,
D = (2(r−b)−line)_A,      V = P+2Q−L.
```

Sulla gamba C, `D_sr=P_sr=0` dà `bp_C=cp_C=−ap_C`, anche dopo lo shift. Quindi definendo `Z=b_C`, `Y=(bp−g)_C`, `X=(b−ap−g)_C` abbiamo `X=Y+Z` e `(cp+b−g)_C=X`. Sulla gamba B poniamo

```
F=(bp+c−g)_B, H=(bp−g)_B, U=c_B=F−H,
G=(tail+c−dp)_B, J=(k bp+(k−1)(c−d0)−g)_B.
```

Le cinque componenti originali, negli offset locali `[14,16,15,23,0]`, sono nell'ordine:

```
−t · X⊗(L+P)⊗F
+t · X⊗(L−Q)⊗H
+t · Y⊗P⊗G
+2t· Y⊗(Q−L/2)⊗J
−t · Z⊗D⊗U.
```

Si sostituiscono con:

```
+t · X⊗(P+Q)⊗(H−2F)
+t · Y⊗P⊗(G−J)
+t · Y⊗V⊗(J+U)
+t · Z⊗(V−D)⊗U.
```

Per verifica: la somma delle prime due originali, divisa per t, è `X⊗[(P+Q)⊗(H−2F)+V⊗U]`. Le due originali con Y danno `Y⊗[P⊗(G−J)+V⊗J]`. Usare poi `X=Y+Z` e sottrarre `Z⊗D⊗U`. Non serve mai invertire un vincolo ulteriore, quindi la formula è simbolica in ogni d permesso dalla primaria (e in ogni campo in cui le formule sorgenti e i cambi di base siano validi).

## Rapporto con flip, pruning e novità delimitata

Non scopriamo un'operazione non ottenibile nel flip graph. È la composizione di **quattro shear elementari su coppie con fattore comune**, seguita da una fusione:

1. Nel gruppo X, sulle due colonne A `(L+P,L−Q)`, il cambio a `(V,P+Q)` è il prodotto delle matrici elementari `[[1,0],[-2,1]] · [[1,1],[0,1]]`; in B si applica il contragrediente, incluse le scale. Sono due flip ordinari.
2. Nel gruppo Y, `P` e `2Q−L` si cambiano in `P,V=P+(2Q−L)`: uno shear (assorbire prima il fattore 2).
3. I due gruppi ora hanno in comune V; `X=Y+Z` è un altro shear che rende visibile il fattore Z. Il termine esistente a offset 0 condivide con esso anche U e i due termini si sommano.

Nessun prodotto era semplicemente zero nei cinque selezionati. Un solo pruning per fattore comune non basta: il rango dei corrispondenti blocchi X e Y è 2. La novità **qui verificata** è l'istanza simbolica uniforme e il risparmio di rango sui file/snapshot locali, non il meccanismo elementare dei flip, una minimalità delle mosse, o una rivendicazione di priorità su ogni catalogo pubblico.

## Riproduzione e controlli

`lita_triangle_bridge.py` scopre la configurazione nei file concretamente tagliati; `lita_replay_boundary_family.py` fissa le posizioni della famiglia, riesegue solo la nuova identità locale e confronta i cataloghi esportati. Ogni output passa un controllo esatto del delta locale prima del salvataggio, poi `verify_triangle.run` (compilato dal `verify.cpp` dell'utente): tutte le equazioni di Brent e tre prove con blocchi non commutativi. La prima ricerca aveva un errore di cambiamento di base nei coefficienti di `X,Y,Z`; i candidati falliti sono in quarantena e non fanno parte dei risultati. Le versioni attuali correggono quel cambio e i digest sono di questi file soltanto.

## Esito consolidato

Verifica globale finale: **26 schemi**, **8.929.499.792** equazioni di Brent a residuo zero e **78** prove a blocchi non commutativi. Tutti migliorano di un prodotto anche la **chiusura locale precedente** al 18 dicembre 2026, non soltanto il file di partenza. La ricomputazione a lato ≤32 produce **70 formati migliorati complessivi**: 26 schemi diretti e 44 derivati via crop/split/prodotto, tutti −1 sul precedente limite locale. I risultati quantitativi completi e i digest sono in `C-FMM-17-final-summary.json`, `C-FMM-17-global-verification-final.jsonl`, `C-FMM-17-closure-changes.csv`. Nessun confronto con schemi non compresi negli snapshot locali è implicito.

Il sotto-blocco isolato dei cinque termini portati a quattro ha proiezioni di fattore di ranghi `(4,4,2)` sui campioni controllati nell'ordine originario `(A,B,C)`; poiché le quattro direzioni B sono indipendenti e tutte le forme C sono non nulle, anche le quattro coppie B⊗C sono linearmente indipendenti (applicare le forme duali della base B). L'appiattimento A ha quindi rango 4 e una riduzione 4→3 isolando esattamente lo stesso blocco è impossibile su quei campioni. Il blocco **intero** del vertice tagliato scende da 14 a 13 termini. Per N=16 e 20 il controllo Koszul in `C-FMM-18-boundary-koszul-p3-16-20.json` certifica lower bound 12 su Q, non 13. Il fit diagnostico `C-FMM-19-boundary-cp12-n16-6.json` non ha raggiunto residuo zero; non costituisce un limite inferiore.

Controllo ai bordi del dominio: ho anche rigenerato dal sorgente `d=4,5,6,7` e verificato integralmente i quattro output 346, 612, 982, 1472. Le rispettive chiusure pubbliche/locali sono 266, 528, 900, 1442: sono verifiche parametriche della formula, **non** nuovi limiti per quei formati, e non sono incluse nel conteggio dei 26.
