# C823 · Nuova carta audit: tripla+binaria entrambe sul Q piccolo, cubo puro su P

Non identificare questa carta con «ecc+cubo sul piccolo Q» (chiusa C822) né con «due triplette sul piccolo Q» (C637/C638). La forma centrale con un nodo ripetuto ammette a priori questa combinazione. Il cubo singleton P è puro, quindi S_P=β_P rank5: cinque dyadi con famiglie basi esatte su R*+X* e R*+Y*, biortogonali per β_P.

Sia v la gamba inattiva binaria, f,g le sue due gambe attive normalizzate su Q, u,w le Fourier della tripletta, m la sua media raw. La massa della tripletta è Γ=1 (Q rank1; la binaria pesa zero su Q³) e il bilancio Q² dà m=−v. Quindi
`H_Q=ω u⊗w+ω² w⊗u+v²+f⊗v+v⊗g`,
`W=span(u,w,v,f,g)`, dim≤5, rank H_Q≤4. Il blocco reverse è addirittura separato:
`H_Q|_{Y×X}=β_Q|_{Y×X}`, rango2, e gli altri blocchi nelle righe Y e nelle colonne X sono nulli (tutte le a annullano Y, tutte le b annullano X). Il rimanente blocco (R+X)×(R+Y) è −S_Q. Dunque
`r_Q=rank S_Q=rank H_Q−2≤2`.
I due supporti raw contengono Y* (sinistro) e X* (destro), quindi W contiene X*+Y*, e ha al più **una** covariante interna. Se W5, il blocco Fourier è invertibile rank2, quello binario rank2 e si ottiene esattamente due Q-active/tre P-only.

## Riduzioni con r_Q=2
Se W puro esterno, entrambe le Q-active annullano R. Le tre P-only sono basi su R e, dal fatto che S_P non ha misti R–X,Y, tutte le loro a,b annullano X,Y. T(z,x,y) con z∈P+R avrebbe quindi soltanto due dyadi Q per il blocco fisico 2×2 pieno, impossibile. Se W ha n interno ma **uno solo** dei due supporti Q-active ha componente interna, ad es. B_Q puramente Y*, allora le b P-only|R sono basi (S_P(·,R) rank3); dalle slice S_P(X,R)=0 le tre a P-only annullano X. Per z∈P+R0, R0=ker n, raw Q è spento sul centro e restano solo i due Q-active nel blocco fisico y z x di dimensione 3. Impossibile; duale se A_Q puro X.

Pertanto r_Q=2 e W5 implica entrambi i supporti A_Q⊂X*+Cn,B_Q⊂Y*+Cn con componente n. Il raw comune `span(u,w,v)=supp_L(H_Q)∩supp_R(H_Q)` contiene esattamente una pura X, una pura Y e una componente interna. Per z∈P+R0, la restrizione T(z,x,y) è realmente a una sola rotazione **per tutte le ordinarie** (a_i(Y)=b_i(X)=0), raw Q e cubo P spenti su quel blocco. Le tre P-only proiettano in **una sola** direzione dyadica su X×Y: le loro a(X) sono proporzionali nello spazio degli slot alla relazione fra le b|R0 (dal misto S_P(X,R0)=0), e le b(Y) analogamente. Quindi le due direzioni Q e la direzione P esterna sono tre rank1 indipendenti e appartengono tutte all'iperpiano fisico P+R0; ogni dyade esterna (A,B) soddisfa B n^∨ A=0. I pesi delle Q-active sono simultaneamente vincolati dalla biortogonalità relativa a β_P (sul prodotto esterno più la covariante n). È una carta concreta da sfruttare, non ancora esclusione.

Se r_Q≤1, allora dim W non può essere 5 (H_Q avrebbe rank4). Dunque W è puramente esterno, e le Q-active a,b sono pure proiezioni X,Y. Restano 4 o 5 P-only; il conto precedente non basta perché non si possono uccidere tutte le proiezioni esterne da 3 basi su R. Questi casi non sono ancora decisi.
