# C824 · Chiusa completamente la ripetizione tripla+binaria sul Q piccolo (cubo puro P)

Contesto C823, ma non occorre separare i ranghi o le componenti interne. Il cubo singleton P è puro; la slice ordinaria S_P=β_P rank5, quindi tutte le a ordinarie annullano Y e tutte le b annullano X. Sul piano E=Y, segue H_Q(E,·)=β_Q(E,·) rank2 e H_Q|_{E×E}=0, e la cubica raw su E è zero (vera cubica Y³=0, tutte le ordinarie hanno a=0, il cubo P spento). 

Dalla normalizzazione di C823, la tripla raw ha media −v, Fourier u,w; la binaria ha fattori f,v,g. Pertanto su D la cubica raw è `u³+w³−v³+3vuw+3fvg`, e il pairing
`H_Q=ω u⊗w+ω² w⊗u+v²+f⊗v+v⊗g`.
Sulla retta (o piano) `E∩ker v`, cubica zero e diagonale H zero impongono `u³+w³=0` e `uw=0`; quindi **u e w entrambe zero** lì. Se v|E=0, segue H_Q(E,·)⊂C v, rango≤1, assurdo. Altrimenti u|E,w|E sono proporzionali a v|E. Il pairing H_Q|E×E prende la forma `c_0 v²+f⊗v+v⊗g=0`. Restringendo il primo e poi il secondo argomento alla linea ker(v|E) si ottengono f e g zero su quella linea. Quindi tutte le raw su E sono proporzionali a v|E, nuovamente H_Q(E,·) rank≤1, assurdo.

**Conclusione:** questo copre la configurazione audit rimasta con due eccezioni miste ripetute su Q piccolo. La configurazione duale nel senso dei nodi, binaria+tripla su P grande e cubo Q, non è la stessa (β_P|K può avere Gram nonzero) e resta da trattare. Non un lower bound rank22 globale.
