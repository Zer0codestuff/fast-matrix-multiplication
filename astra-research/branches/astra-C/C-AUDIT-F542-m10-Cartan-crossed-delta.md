# Revisione breve F542 a m=10: nuovo ordine Cartan/derivata e dimensioni cross

Controllo richiesto del delta rispetto a F541/F502, non dell'intera nuova prova. Lo scope resta rango esatto su Q. Ho verificato la versione locale parametrica F542 e l'enumerazione F543.

## Ordine m=10: niente precedenze circolari

A \(\mathrm R=84\), \(r=24\), \(H\le l+20\), \(5\rho+l\le40\), e \(p=10+l\). Dopo l5 escluso uniformemente, la crescita generica vale su \(\dim V\ge6\): due tali minimali si intersecano; il loro massimo è proprio perché \(P\ge16\), e il pivot generico evita il prodotto. Si ottiene \(\dim \sum F_i(V)\ge\dim V-4\). Non si invoca ancora assenza di kernel comune.

Per ρ6, l≥11 è già escluso numericamente. Per ρ5 e l=11,12,13 i soli profili sono (5,2,2,1,1),(5,2,2,2,1),(5,2,2,2,2); il tipo common-two-input è costretto (k=6,7,8 e quattro generatori). Sul kernel fisico di dim8 la rank massima ristretta è3, crescita→immagine≥4; la contribuzione skew≥15 usa solo rango e non il kernel. La skew quoziente è ≥17,19,20, totale≥32,34,35 contro31,32,33. Quindi p≤20. A questo punto si può usare F500/F507 per la sola conclusione di iniezione dei 21 pesati quadratici da un nonzero kernel comune generico; non serve già la conclusione separatrice finale di F500. Ora sì il kernel comune è vietato. Le discesi residuali usano r_local+5 (contro r_local+3 a m8), soglia ≥6 quando r_local≥1 e immagine minima r_local+1. L'ultimo test rank4 diventa fisico di dim6 con immagine≤1, vietato. Non trovo circolarità.

## Crossed ledger a m=10

Il confronto esteso è \(H_Z\le l_Z+20-4q\) e \(5\rho_Z+l_Z\le40-8q\) con \(h=10+q\) e \(r=24\). Enumerazione F543 e script indipendente F541 concordano: \(q=4\) nessuna partizione; \(q=3\) solo (rho_Z,l_Z)=(2,3),(2,6) per rho5, eliminati come F459 con intersezioni fisiche rispettivamente ≥8 (kernel a due input) e ≥9 (iperpiano (1,1)); limiti prodotto 13 e 14. A q2, la saturazione (4,4,H16) ha fonte \(50+16-2=64\), bersaglio \(4+5(24-12)=64\), proiezione G di rango \(24-16=8\) lascia E dim2 indipendente da m. La correzione F445 si applica; gli eigenblocchi hanno fibra al più2 e costo \(90>84\). Nel residuo (3,l_Z=4), l'esatta perdita di 10 coordinate nella skew originale H26 resta intatta; Hessiana rank5 non può fattorizzare nel quoziente4.

A q1, in F483/F503 le minime intersezioni rilevanti m−4=6, m−2=8, m−1=9 e i rispettivi prodotti 11,13,14 sono nel nuovo regime di crescita. Rank4,H20: il primo kernel esteso ha dim7; ogni restringimento di rank r_local contiene un fisico \(\ge r_local+6\), la soglia richiesta. Rank5,H20 (e I=0 per F486): kernel esteso dim6; se fisico è già vietato da crescita, altrimenti N fisico dim5. Se DN ha dim10, il codice fisico di intersezione ha dim≥9, supporto≥14 nodi, ≥68 slot visibili (54+14), ≤16 eliminabili, 35−16=19 discrepanze contro upper \(24-14+2=12\). Se DN ha dim11, prodotto esteso nonsingolare 6×6→11: 40 shift contro \(24-16+1=9\). Il caso con zero divisore dà fuori G 6×5→10, almeno14 nodi, 45−4=41 shift contro upper \(24-14+1=11\). L'uso di \(|G|\le4\) rimane legato al passaggio gruppi come in F541.

## Esito e piccole formulazioni

Il nuovo §Cartan/h a m10 passa il check di ordine, profili e dimensioni. Il criterio r=2m+3⇒l5 prima di partire da R84 elimina la dipendenza dal benchmark pubblico. Ho lasciato la parte delle curve virtuali, gruppi piccoli e poli del finale ai passaggi di audit separati. La formulazione finale deve mantenere il campo Q: la Hessiana scalare rank5 usa il teorema Gale razionale, pur permettendo chiusura algebrica nelle classificazioni.
