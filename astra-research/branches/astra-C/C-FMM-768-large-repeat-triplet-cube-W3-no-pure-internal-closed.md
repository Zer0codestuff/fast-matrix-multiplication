# C768 · Chiusa completamente la tripla+cubo grande raw3 senza covettori puramente interni

Contesto della carta C767: P grande ripetuto da tripla+cubo, Q singleton, W_P=3 e `W_P∩R*=0`. Sopra C, **questa carta è impossibile**.

Da C767, ci sono due Q-active e tre P-only, con le a,b delle P-only indipendenti su R. La disuguaglianza sul kernel raw dà `rank raw_P(X)+rank raw_P(Y)≤3`; quindi esiste un asse spento per il raw P in una delle ali. Per dualità sia x₀∈X nonzero un asse spento. La vera slice P mista R×x₀ e x₀×R è zero, la correzione raw P muore su x₀, e le Q-active hanno **entrambe** le gambe a,b nulle su R (Q singleton, slice Q pura esterna). Quindi, dall'indipendenza su R, tutte le P-only a e b uccidono x₀.

Per z∈P+R e y∈Y, la traccia fisica è `T(z,x₀,y)=y z x₀`. La correzione eccezionale P muore su x₀; la correzione singleton Q muore su z (Q puro al centro e piano esterno, C639); le P-only muoiono su x₀. Dunque tutta la traccia in quest'ordine proverrebbe da

`Σ_{i Q-active} g_i(z) a_i(x₀) b_i(y)`

perché i due altri ordini ciclici hanno a_i(z)=b_i(z)=0. Ma **span dei b_i|Y di tutte le Q-active ha dimensione al più1**: per l'indipendenza delle loro a_i, è precisamente `rank(S_Q|D×Y)`, e lì β_Q è zero, mentre H_Q ha un unico asse raw su Y (C639). Pertanto l'immagine del blocco precedente come forma in y ha dimensione ≤1. La fisica con z che varia in P+R=Mat₂ fa scorrere z x₀ su tutta X, dando 2. Contraddizione.

Resta il caso W_P3 con W_P∩R* nonzero, o W_P dim2/rank H_P1 già isolato C646. Nessuna conclusione per la formula rank22 generale.
