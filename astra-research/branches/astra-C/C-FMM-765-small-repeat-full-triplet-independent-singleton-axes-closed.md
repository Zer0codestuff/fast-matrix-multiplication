# C765 · Q piccolo tripla+cubo pieno: chiusa la carta Q di rango ordinario 2 con assi P indipendenti

Profilo residuo C644: p7 F2 split h_out=1, una tripla singleton su P grande; una tripla e un cubo ripetono Q piccolo. Tutte le wedge vere e attive. Assumo **W_Q=3** per i raw del nodo Q, e che le proiezioni esterne X*,Y* del piano singleton U_P congiuntamente abbiano rango2, cioè **U_P∩R*=0**. Con l’ipotesi aggiuntiva rank S_Q≤2 allora il profilo è impossibile. (Le due proiezioni singole hanno rango1 ciascuna e le cinque ordinarie sono indipendenti per C644.)

Denota H_P,H_Q le correzioni eccezionali, S_P,S_Q le somme ordinarie di volta in volta della slice. La bilineare H_Q sul supporto raw è nondegenere (media e due Fourier, Γ+δ=1 e pesi nonzero). La slice Q fisica β_Q ha solo il blocco Y×X.

## Riduzione del rango ordinario Q

Uso come ipotesi **rank S_Q≤2**, senza supporre W_Q già puro esterno. Dopo il lemma sotto vale anche il viceversa in questa carta: se W_Q è puro esterno, allora tutte le Q-active annullano R, e la riga S_P(R,·) ha rango3 perché il kernel richiederebbe β_P(r,·)∈U_P∩R*=0. Ci sono quindi almeno tre P-only, cioè rank S_Q≤2.

**Lemma rank≤2 ⇒ W_Q esterno.** Sia `l=dim(W_Q∩Y*)`, `r=dim(W_Q∩X*)`, e `V=R+X`. Il kernel sinistro di S_Q si proietta su Y con dimensione al più r: per d nel kernel, `β_Q(d,·)=H_Q(d,·)∈W_Q∩X*`, e β_Q identifica Y con X*. La sua intersezione con V ha dimensione `5−(3−l)=2+l`: su V la slice è −H_Q e il rango di valutazione è 3−l. Poiché rank S_Q≤2, il kernel ha dim≥5, dunque `l+r≥3`, ma l+r≤3. Ne segue `W_Q⊂X*+Y*` e rank S_Q=2 (se fosse 1 si richiederebbe l+r≥4). Ora soltanto si deduce che le Q ordinarie annullano R su entrambi i lati, grazie all'indipendenza delle cinque famiglie. Sono esattamente due.

## Esclusione quando rank S_Q≤2 (o, equivalentemente in questo caso, W_Q esterno e U_P∩R*=0)

Le altre tre ordinarie sono P-only e tutte e tre le loro a|R e le b|R sono indipendenti, perché analogamente le due restrizioni S_P(R,·) e S_P(·,R) hanno rango3. Siano x₀∈X,y₀∈Y le rispettive rette che annullano il singleton U_P (C644). Le slice miste `(R,x₀),(x₀,R),(R,y₀),(y₀,R)` di S_P sono zero, perché β_P è zero e H_P annulla questi assi. Le Q possono non avere coefficienti P nulli, ma le loro gambe su R sono tutte zero. Pertanto l'indipendenza su R delle P-only forza tutte le loro a e b a uccidere **entrambi** x₀,y₀.

Considera il vero blocco `T(z,x,y)=y z x`, con z∈span(P,R)=Mat₂, x∈X,y∈Y. Restrizione alle coppie con `x=x₀` oppure `y=y₀`; questo è un quoziente 3D delle matrici 2×2 (una riga e una colonna, sovrapposizione di una entrata). Tutte le P-only e il singleton P muoiono, e la raw ripetuta Q muore su z per purezza esterna e λ_Q(P)=0. Rimangono soltanto **due** ordinarie Q, ciascuna con una sola possibile coefficiente lineare in z nell'ordine fissato: a_Q(z)=b_Q(z)=0, perciò solo `g_Q(z) a_Q(x)b_Q(y)`. Non possono generare un'immagine 3D, mentre z attraversa tutte le matrici 2×2. Contraddizione.

**Stato:** chiusa con certezza la carta con **rank S_Q≤2** (equivalentemente, sotto U_P∩R*=0 e W_Q=3, supporto Q puro esterno). Non è dimostrato che rank S_Q≤2 sia automatico se W_Q ha proiezione interna: la purezza va provata prima di dire che le gambe Q uccidono R. L'argomento fornisce condizioni necessarie globali, non un lower bound rank22.
