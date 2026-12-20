# C646 · Grande P ripetuto da tripla+cubo: supporto tutto interno escluso

Firma C639, caso tripla+cubo sul P rank2, singleton tripla sul Q rank1. Siano W_P le deviazioni e il difetto centrale raw del nodo P. Qui W_P⊂R* (tutto interno). Ciò esclude in particolare W_P dim2 e H_P rank2: infatti in quel caso il supporto comune di H_P è W_P; per r∈K∩Y, H_P(r,·)=0 implica che tutte le forme raw del P annullano r, dunque la sua cubica è zero e le due valutazioni quadratica e cubica su Q annullano il rimanente (β_Q injectivo su Y). Dualmente L∩X=0, quindi le due immagini di rango2 di β_P sui kernel entrano in W_P sia da R+Y sia da R+X, forzandolo interno.

Con W_P interno, anche direttamente K∩Y=L∩X=0 (le forme raw annullano le gambe esterne; stesso test su Q). Dunque S_P=β_P−H_P ha rango≤3 dato che il suo kernel sinistro contiene K⊕Y. Il blocco X×Y è il pieno pairing e il blocco R×R è B=β_R−H_P, rango≤1. Lo skew di B nonzero, perché l'unica tripla su P ha wedge vero e le sue due deviazioni indipendenti sono entrambe in R*. Pertanto rango B=1, B=a⊗b con a,b **indipendenti**. La slice S_Q ha supporto esterno e proiezioni sinistra su X e destra su Y contenute nell'unica coppia di assi u∈X*,v∈Y* della singleton (C639).

Esattamente tre ordinarie sono P-attive (indipendenza C639); i loro fattori sinistri/destri stanno in X+⟨a⟩,Y+⟨b⟩. Scrivi su R `a_i(r)=p_i a(r), b_i(r)=q_i b(r)` nei tre prodotti. Si ha `Σ p_i q_i=1`, `Σ q_i a_i|X=0`, `Σ p_i b_i|Y=0`; ciascuna delle ultime due dipendenze genera il kernel delle tre forme esterne di rango2. Tutti i prodotti Q-attivi hanno fattori che si annullano su R, anche se P-attivi.

Per r,s∈R, x∈X, T(r,s,x)=0 e nessun eccezionale o cubo contribuisce. Dalle ordinarie resta
`a(r)b(s) Σ p_i q_i g_i(x) + b(r) Σ q_i a_i(x) g_i(s)=0`.
L'indipendenza a,b forza (q_i g_i(s)) nella stessa retta di q; quindi tutti i g_i|R sugli indici con q_i≠0 coincidono. Dualmente T(r,s,y) per y∈Y forza tutti i g_i|R sugli indici con p_i≠0 a coincidere. I due gruppi si incontrano perché Σp_iq_i=1.

Infine su R×X×Y il vero blocco è y r x, mentre sui prodotti ordinari sopravvive solo `Σ g_i(r) a_i(x)b_i(y)` (per i P-attivi le sinistre annullano Y e le destre X; per i Q-attivi entrambe annullano R). Sul blocco P×X×Y si ha anche l'identità. Insieme questi quattro blocchi fisici devono generare l'intero 2×2. Ma ogni Q-attiva contribuisce nell'unica retta u⊗v. Se uno dei supporti p,q ha almeno due indici, due coefficienti g_i|R delle P-attive coincidono; coincidono anche in P (normalizzati a 1), perciò le P-attive danno al più due combinazioni sullo span di R e P. Se invece i due supporti sono singoletti devono coincidere, e tale slot è tutto interno (le due relazioni miste impongono a_i|X=b_i|Y=0), quindi anche qui restano due direzioni esterne. In ogni caso span≤3, contraddizione.

Rimangono W_P dim3 con una componente esterna, oppure W_P dim2 e H_P rank1. Non include double-tripla (il suo skew aggregato potrebbe essere zero).
