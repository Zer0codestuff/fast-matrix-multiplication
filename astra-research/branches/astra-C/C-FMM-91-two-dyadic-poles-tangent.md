# C-FMM-91 · Due soli termini con polo 2-adico impongono una terna tangente a rango23 modulo 2

**Risultato necessario, non un lower bound razionale generale.** Supponi esista una decomposizione razionale di MM3 in 22 tensori semplici. Un termine è polare se ha almeno un coefficiente con valutazione 2-adica negativa; questa nozione è intrinseca al **prodotto dei fattori**, non al modo in cui sono scalati i tre fattori. Dal rango F2=23 (Tomar–Rousseau–Rudich, https://arxiv.org/abs/2612.19539) almeno uno deve essere polare. Se i termini polari sono esattamente due, qualunque sia la potenza di 2 al denominatore, esiste una decomposizione minima di MM3 su F2 con una terna della forma

    a' ⊗ b ⊗ c,  a ⊗ b' ⊗ c,  a ⊗ b ⊗ c',

con a', b', c' trasversali alle tre rette a,b,c. In particolare ognuno dei tre modi ripete un fattore esattamente in due gambe, e l'indice dell'eccezione è diverso in tutti i modi. La terna è una W-tangente, non tre prodotti scelti soltanto per supporto.

## Prova locale

I due poli devono avere la medesima valutazione −k: se uno solo avesse valutazione minima, il suo residuo primitivo modulo2 non potrebbe cancellarsi. Moltiplicali per 2^k e assorbi un segno, così si ottengono due tensori semplici primitivi U,V con U≡V modulo 2^k nel localizzato Z_(2). Prendi tre coordinate a_i,b_j,c_l unità per U. L'identica coordinata pivot di V è anch'essa unità modulo 2^k. Normalizza i tre vettori dei due prodotti ad avere pivot 1, raccogliendo un'unità scalare per ciascun intero termine. I coefficienti con due indici pivot provano che i vettori normalizzati sono congrui separatamente modulo 2^k e il coefficiente con tre pivot prova la congruenza delle scalari. Si può dunque scrivere

    U = s a⊗b⊗c,
    V = (s + 2^k s') (a+2^k A)⊗(b+2^k B)⊗(c+2^k C).

Dividere U−V per 2^k e ridurre modulo2 lascia soltanto i tre termini di derivata, più un multiplo di a⊗b⊗c assorbibile in a'. I 20 termini non polari originari riducono a non più di 20 prodotti. Se una delle tre derivate non fosse trasversale, i suoi contributi paralleli a a⊗b⊗c si potrebbero assorbire in un'altra, lasciando rango ≤2 per la parte polare. Se uno dei 20 termini regolari si annullasse, pure si otterrebbe un algoritmo di lunghezza ≤22 su F2. La soglia 23 esclude entrambe le cose. Quindi la riduzione totale è esattamente una formula minima con la terna descritta.

Il viceversa non è affermato. Se si trovasse una terna su F2, il modello di sollevamento sarebbe un confronto fra 20 prodotti regolari e una differenza secante di due prodotti con divisione per 2^k; l'esistenza di una terna modulo2 è solo il primo gradino. Se invece si dimostrasse l'inesistenza globale di qualsiasi terna nelle formule minime F2, ne seguirebbe che un eventuale rank22 razionale richiede almeno tre termini polari (non soltanto almeno due).

**Controlli riceve-dati:** C89 riconta la definizione su 12 schemi locali F2, inclusa Laderman. C90 in corso usa in streaming il dataset pubblico di Perminov, https://arxiv.org/abs/2611.31155, commit 500c2942cf213d8506a9be76118d3c8d06ba5c05, calcola la valutazione tensoriale dei termini e verifica 729 coefficienti modulo2 per ogni schema non polare. Una scansione negativa di un catalogo non è mai una prova sull'intera varietà di formule.
