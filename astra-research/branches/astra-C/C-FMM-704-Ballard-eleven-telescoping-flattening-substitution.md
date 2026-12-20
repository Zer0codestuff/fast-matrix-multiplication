# C704 · Sostituzione telescopica: perdita di flattening su asse non proiettato

Per qualunque tensore `T∈A⊗B⊗C`, applica mappe lineari a B,C ma **non** ad A, ottenendo `T'`. Allora sopra qualsiasi campo,

```
r(T) ≥ r(T') + rank(T_A) − rank(T'_A).
```

Il proof non richiede una slice di rango uno, né un termine esterno di una decomposizione nota. Dopo restrizione al supporto A esatto, sia K il kernel di T'_A in A*, di dimensione k. Se `T=Σ_i a_i⊗b_i⊗c_i` è una decomposizione minima, le restrizioni `a_i|K` generano K* per concisione di T su A. Scegli k di esse come base. Le k valutazioni del tensore proiettato su una base duale in K sono zero: esprimono le k corrispondenti dyadi proiettate `(P_B b_i)⊗(P_C c_i)` come combinazioni delle restanti. Eliminandole dalla somma si ottiene ancora una decomposizione in prodotti semplici, perché solo le gambe a dei restanti cambiano. Quindi `r(T')≤r(T)−k`. Se T non era conciso basta scegliere un complemento al kernel di T_A. Se invece si proietta anche A, **non** si può addebitare la caduta del flattening A con questo argomento.

La variante è più larga dello scambio dei coloops: una sola proiezione può costare ≥2 prodotti, e rank_drop non dipende dal supporto di una lista CP fissata. Possono concatenarsi più proiezioni, e a ogni passo può cambiare l'asse non proiettato. In `fmm_Ballard_eleven_joint_flat_drop.py` tutte le cadute positive sono ricontrollate con ranghi esatti FLINT su interi; la selezione di coordinate concise per il passo successivo è solo una restrizione e non richiede un'uguaglianza di rango tra caratteristica 0 e primo. Le chiusure finali sono o rango di flattening calcolato modulo primo nonzero, o Koszul modulo primo, o quadrato lineare certificato nello span dei minori 2×2 su Q in carta satura (C702).

C688–C700: 39.293 (Koszul) + 2.178 + 554 + 87 + 14 + 1 tra 42.231 dopo crivelli C687, quindi 104 prima dei pilot. La limitazione di budget delle visite non è una dimostrazione di esclusione per i casi non risolti. Gli output C701/C702/C703 devono essere uniti per mask, mai sommando conteggi sovrapposti. La procedura non dimostra niente sulla decomposizione non fissata del tensore MM3.
