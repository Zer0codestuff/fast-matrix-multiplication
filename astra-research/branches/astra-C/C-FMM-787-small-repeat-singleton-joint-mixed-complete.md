# C787 · Chiusura completa del singleton P a proiezione congiunta mista nel piccolo Q ripetuto

Profilo C644, p7 F2 split h_out=1, Q ripetuto eccezione+cubo, P singleton. **Se `dim(U_P∩R*)=1`, impossibile sopra C**, senza ipotesi sulla purezza raw Q. C786 aveva già chiuso ogni raw Q puramente esterno. Qui considero la componente interna.

La singleton mista dà K⊂R+Y e L⊂R+X, perché `U_P∩(R*+Y*)=U_P∩(R*+X*)=U_P∩R*` e le covarianti fisiche devono stare lì. Siano y₀∈K∩Y e x₀∈L∩X nonzero. Se le slice Q hanno kernel della forma

```
ker sinistro S_Q = [V∩ker raw_Q] ⊕ C y₀,
ker destro S_Q = [(R+Y)∩ker raw_Q] ⊕ C x₀,
```

allora da K,L in quegli spazi si deducono rette interne nonzero che annullano il raw Q. Le covarianti di entrambe sono la stessa retta pura R* della singleton, quindi queste rette interne coincidono e C779 dà contraddizione. È ciò che accade in tutte le carte Q interne di seguito.

## Tripla+cubo

Se dim raw W_Q=2, H_Q rank1 ha supporto raw totale generato dalle sue due gambe pure X,Y, e rank2 entrambi gli spazi covarianti coincidono col raw piano e contengono le pure X,Y. In ogni caso sarebbe esterno (C786). Dim raw=3 dà H_Q invertibile e W_Q contenente a∈X*,b∈Y* per le covarianti di y₀,x₀ e un c con c_R≠0. Il supporto raw interno ha rango1, dunque rank S_Q≤3 per C779; rank≤2 forzerebbe W_Q puro esterno dal lemma C765, quindi rank=3. Su V=R+X, S_Q=−H_Q|V, con rango `3−dim(W_Q∩Y*)=2`. Il suo kernel in V è dim3 ed è proprio V∩ker raw_Q. Unite la retta y₀ esterna a V, si hanno le quattro dimensioni del kernel sinistro S_Q. Il duale dà il kernel destro. Si applica l'argomento sopra.

## Binaria+cubo

Rank H_Q1 è pure esterno (C782). Se rank2, i supporti sinistro e destro sono rispettivamente span(f,v), span(v,g) per la formula C640 con v inattivo. La covariante di x₀ dà b∈Y* nel primo, quella di y₀ dà a∈X* nel secondo. Se v è in una delle due rette, tutti i raw sono esterni. Altrimenti i due piani sono span(b,v) e span(a,v); raw totale dim3, e **interno significa v_R≠0**. Ora su V la slice S_Q=−H_Q|V ha rango1, perché la valutazione sinistra del piano span(b,v) su V è soltanto v nonzero; il suo kernel in V è esattamente il kernel raw Q lì (b già annullato, a non necessariamente). Qui occorre correggere la forma del kernel: su V, S_Q si annulla quando **v=0**, non richiede la forma pura X a, che è un fattore destro. Analogamente a destra su R+Y si richiede **v=0**, non il fattore sinistro b. Tuttavia, quando si sottrae y₀ da k∈K⊂R+Y, il vettore rimasto è in **R**, dove a e b sono entrambe zero; quindi per questa applicazione v=0 equivale al raw completo zero. Duale su R.

La dimensione di ker S_Q sinistro è almeno5 (4 in V più y₀), quindi rank S_Q≤2. È almeno2 dalla disuguaglianza di C767: β_Q rank2, H_Q rank2, intersezioni dei supporti pure esterne rank1 su ciascuna ala (v_R≠0). Quindi rank=2 e i kernel si esauriscono come sopra, con v=0 al posto di raw completo zero sui piani. Ne segue la stessa retta comune n invisibile al raw Q e contraddice C779.

**Conclusione:** quando la ripetizione eccezione+cubo sul piccolo Q sopravvive, le due proiezioni del singleton P devono essere congiuntamente indipendenti (`U_P∩R*=0`). In tale carta restano H_Q rank1, binaria rank2 interna o esterna, tripla+cubo piena interna (C766), ed eventuali raw dim2. Nessun lower bound globale rank22.
