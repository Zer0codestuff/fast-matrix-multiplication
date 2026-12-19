# C-FMM-117 · Cinque poli misti: forma necessaria con orbita primitiva W sotto due cubi più profondi

Nel settore ciclico con quattro orbite di taglia3 e 10 cubi, considera esattamente cinque termini 2-adicamente polari: una delle quattro orbite e due cubi. Se i due cubi hanno il medesimo ordine di polo k, maggiore dell'ordine j>0 dell'orbita, ed il residuo primitivo dell'orbita contiene due direzioni uguali e la terza distinta, si ottiene una forma necessaria stretta, senza ancora escluderla. Restano il caso con le tre direzioni primitive uguali e il caso con l'orbita e un cubo al livello più profondo. Se tutti hanno lo stesso ordine sono già esclusi da C116, e le tre direzioni dipendenti distinte o indipendenti sono incompatibili col primo residuo di due cubi profondi.

## Calcolo su direzioni normalizzate

Sia s lo scalare polare dell'orbita e u,v quelli dei cubi. I due cubi si cancellano inizialmente al livello Δ=k−j, quindi dopo normalizzazione pivot le loro direzioni sono d e d+ε, con ε divisibile per 2^Δ. Poniamo ρ=v/s, di valutazione −Δ, e R=ρε integrale. La riduzione del primo residuo dei due cubi è una W costruita su d ed R più un possibile multiplo di d³. Nel caso in esame R è primitivo trasversale e, nel residuo dell'orbita, le due direzioni uguali sono proprio d: il flattening di una W su un piano ha una sola contrazione proiettiva di rango1, e questa identifica univocamente la retta ripetuta. La direzione distinta è d+R a pivot uguale. Tutte le direzioni primitive rilevanti dell'orbita sono traceless per C100. Si può scegliere un funzionale pivot unità su d e sulla direzione distinta: over F2 sono due condizioni lineari indipendenti.

Scrivi le direzioni dell'orbita, in ordine ciclico e allo stesso pivot, come d+α,d+β,d+γ, con α e β pari e γ≡R modulo2. Dall'integralità del grado1 nel complemento pivot segue

    δ = α+β+γ+R ∈ 2^j L^8.

Spezza il complemento pivot come L R ⊕ U', possibile perché R è primitivo. Scrivi α=aR+α', β=bR+β', γ=cR+γ', con a,b pari e c dispari. Parametri ρ ε² e ρ ε³ dei due cubi si trovano puramente sulla direzione R. L'integralità del grado2 su U'⊗R e su R⊗U', usando γ'≡−α'−β' modulo 2^j, dà

    (b−a) α' + (c−a) β' ≡ 0,
    (c−b) α' + (a−b) β' ≡ 0      (mod 2^j).

Il determinante è unità: le entrate incrociate sono dispari, le diagonali pari. Quindi α',β',γ' sono tutti divisibili per 2^j. Nel residuo dei cinque termini polari, le parti fuori dal piano binario P=span(d,R) sono soltanto le tre derivate lineari delle gambe dell'orbita; i termini con due correzioni fuori piano scompaiono. La parte nel piano è integrale perché disgiunta dal complemento nelle coordinate del tensore, ed è ciclica; in dimensione2 un tensore ciclico è simmetrico (verificabile direttamente sulle otto coordinate binarie).

## Contraddizione centrale

Modulo2 il contributo polare è dunque una cubica simmetrica H nel piano traceless span(D,U), più

    O(A,D,U) + O(D,B,U) + O(D,D,C),

dove O è la somma ciclica, A,B,C sono le tre correzioni e U=D+R. La parte wedge del cluster è (A+B)∧D∧U. Le tre orbite nonpolari danno al più altri tre wedge, quindi la Cartan di rango4 impone che questa sia un wedge nonzero e che tutti e quattro i wedge siano traceless. In particolare P0=A+B è traceless, quindi tr(A)=tr(B). Non è lecito annullare separatamente le tracce delle due correzioni: le direzioni originali sono traceless ma quelle dell'approssimazione piana possono avere traccia nonzero al livello j.

Sia t=tr(A)=tr(B), e c0=tr(C); la slice polare centrale è allora

    t(D⊗U + U⊗D) + c0 D⊗D.

Il confronto esatto diag(B)=B(I,·) in F2 forza c0=0 (gli altri otto cubi e le tre orbite traceless non contribuiscono al difetto, D,U traceless). Resta possibile una slice polare di rango2 se t=1, quindi **questo calcolo NON è da solo una contraddizione**. Per chiudere il sottocaso t=1 è necessario confrontare la diagonale quadratica con i template binari come in C108. Si ottiene l'ostruzione all'alternativa t=0 e la forma necessaria sopra per t=1; il caso misto qui analizzato resta in parte aperto.
