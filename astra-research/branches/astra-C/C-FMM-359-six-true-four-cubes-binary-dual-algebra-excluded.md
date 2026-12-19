# C-FMM-359 · p6+4, una eccezione binaria e F=duali×campo: esclusione su ℂ

Applica la normale C358: la sola vera eccezione a due tracce ha uscita nel radicale n, e i due cubi sul nodo duale nonsemisemplice hanno pesi opposti e le loro forme differiscono di un multiplo di n. Il cubo sul campo è puro Q. L'altro cubo, al nodo semisemplice duale, è dentro F: ha valutazione nulla su n, e ogni parte fuori F lungo w₀ avrebbe valutazione in n nonzero (C358).

Scegli (P=E11+E22,Q=E33,n=E12). Allora (D=F^perp=langle h=E11−E22,n,E13,E23,E31,E32angle). La forma n si annulla sia su D che su F. Perciò su (F×D×D) la vera eccezione binaria si annulla (ha una gamba in n), i due cubi di pesi opposti si cancellano (le loro forme coincidono sugli argomenti tutti in F+D), e i due cubi puri si annullano (sono in F, quindi ignorano D). Restano soltanto le cinque coppie ordinarie.

La slice in I ristretta a D è il pairing traccia di rango5 (radicale la retta n). Quindi entrambi gli insiemi di cinque gambe ordinarie sono indipendenti in D*. Per ciascun primo argomento in F, la slice è la somma sulle stesse cinque coppie, e il suo rango è esattamente il numero di coppie con coefficiente nonzero.

Chiama x₁,x₂,y₁,y₂ le coordinate 13,23,31,32 in D, e h* la coordinata h. Le tre slice vere sono
`β_P=2 h*⊗h*+x₁⊗y₁+x₂⊗y₂,quad β_Q=y₁⊗x₁+y₂⊗x₂,quad β_n=x₂⊗y₁.`
Infatti tr(nrs) è la coordinata 21 del prodotto rs; su D rimane soltanto (r_{23}s_{31}).

La slice Q usa esattamente due coppie, di supporto (langle y₁,y₂angle×langle x₁,x₂angle). La slice P usa esattamente tre coppie, disgiunte dalle due di Q per i supporti. La slice n ha rango1 e la sua coppia non può essere una di Q, quindi deve essere fra le tre di P. Allora si dovrebbe poter sottrarre da β_P un multiplo nonzero di x₂⊗y₁ lasciando rango2 (rimangono due coppie indipendenti). Ma il blocco esterno X×Y di β_P è identità 2×2, e (x₂⊗y₁) è la posizione strettamente sottodiagonale: sottrarne qualsiasi multiplo lascia rango2 su quel blocco, più la riga/colonna disgiunte h* danno ancora rango3. Contraddizione.

Con C186 è ora escluso interamente F nonsemisemplice nel caso p6+4 con **eccezione esattamente binaria**. F diagonale con cubi ripetuti resta aperto; per eccezione tripla il tipo duali è ancora aperto.
