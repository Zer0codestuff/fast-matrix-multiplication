# C-FMM-338 · 7+≤1 con un wedge nullo, sei veri tutti attivi, una sola eccezione a due tracce: chiusura su ℂ

C331 chiude il caso F split. C176 applicato ai sei wedge veri e attivi dà F commutativa tridimensionale, con gli altri tipi a radicale nonzero. Un wedge nullo è una cubica simmetrica B supportata su al più due forme. La sola eccezione vera a due tracce su F×F dà λ(x)λ(y)w, con w∈D=F^⊥, quindi non contribuisce su F³. Le cinque vere ordinarie non contribuiscono su F×F.

## F locale: radicale di dimensione2
Su ℂ ogni cubica binaria è somma di al più tre cubi (anche il caso degenere di una forma sola). Quindi su F×F agiscono al più cinque termini: tre da B, un cubo consentito, un quadrato dall'eccezione. Il bound di Alder–Strassen per dim3 locale è cinque. Come in C186, tutte le cinque uscite devono appartenere a F: se una proiezione al quoziente è nonzero, risolvendo la relazione fra i quadrati si elimina almeno un termine e si scende a quattro. Quindi tutte le quattro forme cubiche normali giacciono in F e annullano il radicale per traccia. Soltanto λ(x)λ(y)w potrebbe agire sul radicale, ma la moltiplicazione per I lì ha rango2, e un solo termine dà rango al più1.

## F = ℂ × duali: radicale di dimensione1
Sia n un generatore del radicale, n²=0. Su F³ la cubica traccia è 2x³+y³, con x,y le due valutazioni semisemplici (il blocco dei duali ha dimensione2). In particolare ha supporto precisamente 2D ed è costante lungo n. La formula su F³ è solo (B|_F + b^3) (consenti b=0).

**Lemma.** Se la cubica binaria B e il cubo b³ hanno somma 2x³+y³ dopo la restrizione a F, tutte le forme che servono per B e b si restringono a forme che annullano n. Per provarlo, chiama E lo span (dim≤2) delle restrizioni delle due forme che sostengono B. Se b(n)≠0, differenziando lungo n si trova (b^2inoperatorname{Sym}^2 E), dunque b∈E. Ma la somma ha supporto di dimensione esattamente2 pari a ⟨x,y⟩, quindi E deve coincidere con ⟨x,y⟩: b(n)=0 contro l'assunzione. Ora (D_n B|_F=0). Se le due forme binarie indipendenti prima della restrizione restano indipendenti su F, e la cubica è concisa su di esse, allora B|_F è ancora concisa: una derivata direzionale zero significa che entrambe le forme si annullano su n. Se il supporto effettivo è una sola forma, o se le forme binarie diventano dipendenti, B|_F è un multiplo di un cubo. Non può essere zero, perché la somma non è un cubo; il suo generatore allora deve annullarsi su n. Nel caso di supporto originale dim1 usa fin dall'inizio quel solo generatore.

Segue che il blocco nullo, come tensore simmetrico su tali forme, e il cubo si annullano su n×F. Resta esattamente l'eccezione λ(n)λ(f)w. La relazione nI=n impone λ(n)≠0 e w≠0; la relazione n²=0 impone λ(n)²w=0. Contraddizione.

Combina con C331. Il teorema non riguarda il caso con l'unica eccezione vera a tre tracce, con meno di sei attive, né con più multi-tracce.
