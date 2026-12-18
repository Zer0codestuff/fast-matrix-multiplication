# C-FMM-30 · L'aggregato C07 non si può scambiare nemmeno per degenerazione

Per `d≥2`, `b≥2`, ponendo `m=binom(2d,d)` e `N=m b^(2d)`, i due tensori dell'aggregato C07

```
H_(1,b) ≅ MM_N       e       H_(b,1)
```

hanno uguali dimensioni locali ma **nessuno è una degenerazione dell'altro** sul complesso, neppure proiettivamente. Il limite vale anche dopo potenze tensoriali uguali, lo stesso padding per prodotto con MM quadrato e uguale ripetizione per somma diretta. Non esclude separatori alternativi, fattori ausiliari arbitrari, riduzioni che cambiano le dimensioni o tassi asintotici con scarto.

## Posizione bilanciata e orbite chiuse

Per la fattorizzazione `S_(b,1)` di C07, usa una base `x_γ`, `γ∈[b]^(2d)`, sulla gamba condivisa. La gamba destra ha base `y_(K,γ_K)`, la gamba uscita base `z_(K,γ_Kc)`, per tutti i sottoinsiemi K di taglia d. Il tensore è

```
Σ_K Σ_γ x_γ ⊗ y_(K,γ_K) ⊗ z_(K,γ_Kc).
```

Le slice lungo la prima gamba sono ortogonali, ciascuna con norma al quadrato m: i due indirizzi restanti determinano K e γ. Lungo ciascuna gamba restante sono ortogonali, ciascuna con norma al quadrato `b^d`. Pertanto ogni matrice di Gram di un appiattimento a una gamba è un multiplo dell'identità. Lo stesso vale per `S_(1,b)` nella sua presentazione come scalare×vettore e per `MM_N`. Questi fatti persistono sotto prodotto tensoriale, permutazione delle gambe e somma diretta di copie uguali. In particolare i due H, e le versioni con padding indicato, sono punti a momento zero per il prodotto dei gruppi SL.

Per Kempf–Ness, un vettore non nullo a momento zero ha orbita SL chiusa ([Bürgisser–Doğan–Makam–Walter–Wigderson, Thm. 7.1](https://www.math.ias.edu/~avi/PUBLICATIONS/BurgisserDoMaWaWi_2024.pdf#page=39)); l'identificazione con le marginali di tensori è spiegata in [Bürgisser et al., tensor scaling and moment polytopes](https://www.math.ias.edu/~avi/PUBLICATIONS/BurgisserFaGaOlWaWi_2018FOCS.pdf#page=4). Anche proiettivamente non si può degenerare su un altro punto semistabile fuori dalla propria orbita: da una traiettoria `g_i T = λ_i h_i T`, con `h_i` in SL, una quantità invariante omogenea di grado positivo non nulla sul bersaglio forza `λ_i` a rimanere limitato e lontano da zero, dopo aver scelto rappresentanti convergenti al bersaglio e una sottosuccessione. Il limite normalizzato appartiene all'orbita chiusa SL dell'origine. Se l'invariante si annullasse all'origine si annullerebbe lungo tutta la traiettoria, impossibile. (Le chiusure euclidea e di Zariski delle orbite algebriche complesse coincidono.)

## Separate anche dopo padding

La prova di C07 dà in `H_(b,1)` una slice di rango `(m+e)b^(2d)`, `e=2 binom(2d−2,d−1)` e `0<e<m`, mentre in `MM_N` ogni slice ha rango multiplo di N. In `H_(b,1)` esiste anche una slice standard di rango N: fissa una singola parola γ per il fattore di tipo condiviso e una singola base tipo/parola per ciascun fattore di ruolo scambiato. I tre ranghi sono `m`, `b^d`, `b^d`. 

Per esponente k si usa il Kronecker della slice anomala con `k−1` slice standard: rango `(m+e)b^(2d) N^(k−1)`, non multiplo di `N^k`, mentre `MM_N^⊗k ≅ MM_(N^k)`. Il padding per `MM_q` moltiplica entrambi per q scegliendo la slice di un'unità matriciale nel padding. La somma diretta di copie lascia disponibile la slice anomala in un blocco; sul lato MM la somma dei ranghi dei blocchi resta multipla. In entrambi i sensi, quindi, la possibile degenerazione contraddirebbe contemporaneamente chiusura dell'orbita SL e invarianza dei ranghi delle slice nell'orbita GL.

È un ostacolo specifico alla proposta di omettere il separatore mantenendo le stesse popolazioni uniformi e di sostituire lo scambio canonico con una degenerazione dello stesso formato; non è un limite sulla migliore ricorsione con tensori aggregati diversi.
