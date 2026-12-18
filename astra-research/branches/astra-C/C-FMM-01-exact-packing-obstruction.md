# C-FMM-01. L'ostacolo esatto al packing polinomiale senza degenerazione

Il limite quadrato standard non è un bersaglio aperto dal basso: il [preprint OpenAI del 24/11/2026](https://github.com/openai/math/tree/main/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026) dichiara (omega=9/4) sopra ogni campo per il modello di identità formali; il [preprint di Vassilevska Williams](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) dichiara gli esponenti rettangolari corrispondenti. L'obiettivo costruttivo qui è rendere il 9/4+ε meno galattico o distinguere esattamente i formati di packing per cui è inevitabile una degenerazione. Baseline costruttiva: [Rafael Pass, Matrix Multiplication from Polynomial Packings](https://arxiv.org/abs/2610.28627), Teoremi 3.1 e 4.3.

## Lemma del kernel, qualsiasi campo

Sia (A) un **input comune** di lunghezza (a), e (s=a+b-1). Si desiderano (f) prodotti Full (secondo ingresso di lunghezza (b), uscita (s)) e (g) prodotti Mid (secondo ingresso (s), uscita centrale (b)), con tutti i secondi ingressi indipendenti. Le primitive sono (c) prodotti Full, con secondi ingressi di lunghezza (b+t) e uscita (s+t); nella sorgente ciascun primo ingresso può anche essere una diversa mappa lineare del medesimo (A). Encoder e decoder lineari sono fissi sul campo. L'asserzione riguarda una *restrizione esatta*, non un limite tramite ε, e non copre primitive con proiezione d'uscita o sharing diverso.

Se tutti i (c) primi ingressi sorgente sono nonzero come mappe, una specializzazione **generica** di (A) (lavorare sopra (F(A_0,dots,A_{a-1})) evita problemi per i campi finiti) rende il blocco diagonale di moltiplicazioni sorgente iniettivo sul lato destro. L'encoder del lato destro deve anch'esso essere iniettivo: altrimenti il kernel darebbe un vettore distrutto per **ogni** (A), benché il tensore bersaglio sia conciso sul lato destro. Ogni coefficiente del destro Full compare; nel Mid ogni coefficiente destro compare in almeno uno dei coefficienti di uscita al variare della posizione del monomio di (A).

Anche il decoder deve essere suriettivo, per concisione sul lato d'uscita (nessuna relazione lineare universale tra le uscite Full o Mid). Se alcune sorgenti hanno primo ingresso identicamente nullo, rimuoverle: per (c'le c) effettive, la stessa dimostrazione per (c') dà un limite almeno forte quanto quello dichiarato con (c).

Per (A) generico ciascun Full bersaglio ha rango (b). Ciascun Mid ha rango (b): ad esempio la specializzazione al monomio centrale (z^{a-1}) produce un sottoblocco identità (b	imes b). Il kernel dell'intero prodotto bersaglio, visto come mappa lineare del lato destro, ha dimensione (g(a-1)). Dall'iniettività prima del decoder, questo kernel vive in uno spazio di dimensione al più
[
 c(s+t)-(fs+gb).
]
Ne segue la disuguaglianza esatta
[
 oxed{c(s+t)ge(f+g)s}.
]
In particolare, per il gadget (c+2) per (c) ((f=c+1,g=1)), **un packing esatto richiede (ctge2s=2a+2b-2)**. Il gadget degenere di Pass basta a (ct=a+2b-1=s+b): i (a-1) slot mancanti sono precisamente il deficit di rango generico. Non può essere reso esatto a geometria invariata da un decoder lineare migliore, anche con precodifica differente di (A) per sorgente.

## Conseguenza per l'amplificazione di Pass (non un limite generale)

Nella stessa architettura a due fasi del Teorema 4.3, sia (r=(f+g)/c>1) il rapporto dei numeri di prodotti e (ho=lim L'/L) il fattore di lunghezza. La fase asimmetrica ((a,b)=(L',L)), (t=L'-L), e il lemma richiedono (ho-1ge(r-1)(ho+1)), cioè (hoge r/(2-r)), con (r<2). Ma (r/(2-r)ge r^2). L'esponente fornito da quella specifica amplificazione, ((3/2)logho/log r), è quindi **almeno 3** per i packings esatti Full-only. Il passaggio via degenerazione non è una formalità eliminabile nella classe: per evitare l'ostacolo serve una primitiva non iniettiva, una diversa struttura di sharing o un altro schema di amplificazione.

Non è un limite ad algoritmi esatti generali, al rango tensoriale, o al modello di Pass dopo la conversione di Bini. Non ne rivendichiamo priorità. Prossima pista: cercare un'estensione esatta con **sorgenti anche Mid**, che renda disponibile il kernel necessario senza crescita dei coefficienti, e caratterizzarla tramite i blocchi di Kronecker quando (a=2).
