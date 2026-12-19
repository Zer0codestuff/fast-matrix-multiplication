# C-FMM-344 · Chiusura complessa di p6+≤3, sei wedge veri/attivi, una sola eccezione tripla

C343 lascia soltanto: rank H=3, rank Q₂=rank Q₃=1; W è lo stesso supporto di H su entrambe le gambe, dim W=3, ed è contenuto nell'intersezione dei supporti A_L,A_R della matrice `A=β₁−Q₂−Q₃=H+R₁`. Come in C343, per la dipendenza fra le quattro equazioni di questi supporti, almeno uno degli archi 23/32 è assente da entrambi. Scambiando 2 e 3, supponi sia 23.

## Coppie esatte delle slice 2 e 3
L'assenza di 23 a sinistra impone che la retta sinistra di Q₂ sia pura21; l'assenza di 23 a destra impone che la retta destra di Q₃ sia pura13. Dalle decomposizioni di β₂=21⊗12+23⊗32 e β₃=31⊗13+32⊗23 in due coppie, le coppie si scrivono (normalizzando i coefficienti dei singoli termini):
- Slice 2: (21⊗(12+u,32)) e ((23-u,21)⊗32).
- Slice 3: ((31+v,32)⊗13) e (32⊗(23-v,13)).

Infatti la prima sottrazione lascia rango1 soltanto quando il coefficiente sulla coppia diagonale rispettiva è quello prescritto dalla slice. In particolare i supporti A_L,A_R proiettati via eliminazione delle coordinate 23,32 si mandano entrambi **iniettivamente** nello spazio quadrimensionale S=span(12,13,21,31), dove ciascuno ha immagine S. Il prodotto R₁ e H sono supportati dentro A_L×A_R.

## Slice nell'arco 23
Fissa il primo argomento a E23, poi restringi gli altri due a S, ora visto come spazio di matrici. L'eccezione e il suo cubo si annullano perché la coordinata 23 è assente da W; i cubi P₂,P₃ pure. Le due coppie uniche delle slice 2/3 (le seconde nella lista) si annullano, perché una delle loro gambe traceless è la coordinata 32, assente in tutti e tre gli argomenti. Nelle coppie condivise Q₂,Q₃ nessuna gamba traceless vede 23, quindi contribuiscono solo le valutazioni della forma centrale in E23, moltiplicate per 21⊗12 e 31⊗13 dopo la proiezione. Similmente R₁ ha la coordinata 23 assente su entrambi i lati, e quindi contribuisce una costante per la sua proiezione (R'_1). La vera slice è 31⊗12. Il coefficiente di (R'_1) non è zero, quindi
`R'_1 ∈ span(31⊗12, 21⊗12, 31⊗13) ⊂ span(21,31)⊗span(12,13)`.

## Contraddizione dei supporti
Dividi S come (O=langle12,13angle) e (I=langle21,31angle), prima O poi I sui due lati. La proiezione di A ha blocco O×I invertibile (è β₁), blocco I×O (contributi Q₂,Q₃) e gli altri due blocchi zero. Sottrarre (R'_1) cambia **soltanto** il blocco I×O. Quindi (H'=A'-R'_1) ha supporto sinistro che contiene O e supporto destro che contiene I, per il blocco O×I invertibile e disgiunto dall'altro. Tuttavia i due supporti di H' coincidono: entrambi sono l'immagine del medesimo W sotto la stessa proiezione, che è iniettiva su W. Quindi lo spazio comune conterrebbe O+I di dimensione4, benché dim W=3. Contraddizione.

Combina con C343, C342 e C339. Con C331, **p6+≤3 con tutti e sei i wedge veri e attivi e una sola eccezione multi-traccia è impossibile sia per eccezione binaria che tripla**; senza eccezione c'è C185. Questo non chiude p6+4 o e≥2, né il caso 7+1 a un wedge nullo quando lo slot binario ha rango3 e non si può convertire in due cubi.
