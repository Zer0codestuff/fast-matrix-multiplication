# C-FMM-57 · Rilassamento per grado0 non minimo o con libere spente

Estende C53 ai proiettati grado0 arbitrari di lunghezza s0≥7, e prova 1.600 profili interi (2 oppure 3 orbite libere). È un rilassamento conservativo, non decide le equazioni. Per u=3, scartiamo qui **tutti** i casi tranne:

```
(u0,s0)=(2,7): j come permutazioni di (1,1,1),(1,1,2),(1,2,2);
(u0,s0)=(3,7): esclusi già da C53;
(u0,s0)=(3,8): j come permutazioni di (1,1,1),(1,1,2),(1,2,2).
```

Qui u0 è il numero di libere attive a grado0 e j_a conta le coppie attive a grado0 della retta a. Le configurazioni vive a u=2 sono registrate nel log; non tutte passano necessariamente ulteriori filtri (ad esempio C51/C53).

## Condizioni necessarie senza fissare il rango dei singoli insiemi Strassen

Le r=u+j_a componenti di riferimento per un grado a sono tutte le libere e le coppie attive a 000 nella retta a. Per qualche numero k_f di libere e k_l di quelle coppie con scalare a nonzero, k=k_f+k_l≥max(0,2−c), sia A,B il rango nei lati 0-grado dei due fattori vettoriali su tale insieme scalare-attivo. Tra questi k semi, almeno k0=max(0,k_f−u+u0)+k_l proiettano termini nonzero a 000. Pertanto

```
s0−k0+min(k0,A B) ≥ 7
```

(la somma dei k0 addendi si può espandere in A×B direzioni sui due fattori, e non può abbattere MM2 sotto 7). Usare il minimo k0, invece di quello effettivo, rilassa la disuguaglianza. Se k0>0, A,B≥1. Come in C53,

```
4 ≤ h+r−k+min(k, min(2,z1+k−A) min(2,z2+k−B)).
```

Inoltre i contributi grado0 delle sole **libere** nei due fattori hanno rango ≤A+u−k_f, B+u−k_f (e comunque ≤u). Incrocia questi due cap per ciascuno dei tre gradi con le esigenze in uscita delle tre pure vere: bound delle libere nel fattore di grado0 in uscita, più j_a coppie corrispondenti e h aggiunte, deve essere ≥4. Queste condizioni non richiedono che i k sottoinsiemi dei tre gradi siano compatibili tra loro: la scelta indipendente è un ulteriore rilassamento.

Infine usa la copertura di eventi `(h,z1,z2,c)` C53. Ci sono k_active=s0−u0 piccole attive a 000, con costo k_active+Σj_a. Il costo disponibile off-0 è L=22−4u−k_active−Σj_a. Ogni fisso off-0 compra 1 evento, ogni coppia off-0 al massimo una delle triple del C53 (altrimenti 2 o meno, acquistabili a parità di costo con fissi). Per ciascuna domanda minimizzata e compatibile con i cap nei tre gradi, sottrai al numero di eventi il massimo impacchettamento disgiunto di triple. Se nessuna domanda entra in L, il profilo è escluso.

Riproduzione `python3 fmm_v4_resource_general.py` (usa fmm_v4_responsive_relax.py per l'audit dei coset e l'impacchettamento). Output `C-FMM-57-v4-resource-general-result.json` e `...log`. I casi che sopravvivono qui **non** sono candidati a decomposizione, soltanto finestre numeriche in cui le condizioni necessarie non bastano.
