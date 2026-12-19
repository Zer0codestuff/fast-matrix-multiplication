# C417 · Chiusura complessa della singola eccezione a due tracce in p6+≤4

**Teorema.** Non esiste formula ciclica esterna di MM3 con sei wedge veri tutti attivi, al più quattro cubi e precisamente una orbita a due tracce (le altre cinque a una sola). C331, C351, C357, C359, C384, C396, C406 e C412 riducono a: F diagonale, due cubi ripetuti su 2 (non sul nodo 1 dell'eccezione), H₁ di rango2, e (z∈O₂) o (z∈I₂) per la singola direzione fuori diagonale dei due cubi ripetuti. Qui chiudo questo residuo. Non riguarda una eccezione tripla, più eccezioni, o wedge inattivi.

Per dualità assumi (z∈O₂). Sulle slice diagonali:
(H₁=v⊗w+w⊗u+w⊗w,quad H₂=κ z⊗z) con κ≠0, (H₃=0).
Le cinque coppie ordinarie sono indipendenti (C385). La slice ordinaria S₂=β₂−κz² usa due coppie, con supporti sinistro O₂ e destro un sottospazio di (I₂+⟨z⟩⊂I₂+O₂). La slice β₃ usa due coppie O₃×I₃, disgiunte. L'ultima coppia R₁ è soltanto su 1. La slice S₁=β₁−H₁ ha rango≤2 (C395/C396): su entrambi i kernel ordinari la β₁ ha valutazione nonzero e uguale a H₁, quindi il supporto combinato dim≤3 è ridotto di uno nel residuo. S₁ usa al più una coppia q degli altri gruppi, e
`A=β₁−q=H₁+R₁.`

Su un **3-ciclo di traccia corretto**, le coppie del gruppo 3 si annullano perché chiedono uscente poi entrante allo stesso vertice; le due del gruppo 2 chiedono uscente da 2 seguito da una forma in I₂+O₂, ma il prossimo arco è fra i due altri vertici. Quindi ben si annullano anche con il grafico aggiornato. La parte cubica dei nodi ripetuti su D è (τ z³), sostenuta su O₂, quindi ignora almeno due archi del ciclo. Questo permette di riutilizzare i casi di supporto C331: se q=0, oppure se q è una delle coppie di β₃, tutte le relative contraddizioni di C331 si applicano, scambiando 2 e 3 per il secondo caso. Restano le coppie q del gruppo S₂.

## Grafo di S₂
Poni (a,b,c,d,e,f=12,21,13,31,23,32) come covettori e scrivi (z=lambda b+mu e). Le coppie di S₂ stanno in
[
O₂=langle b,eangle,qquad
langle r_a,r_fangle,quad r_a=a-kappalambda z,quad r_f=f-kappamu z.
]
Scrivi (q=gamma l⊗r), con l∈span(b,e) nonzero e (r=xr_a+yr_f
e0). Poiché r ha parte nonzero x a+y f in I₂, r∉I₁. Siccome l∉O₁, rank (A=β₁−q=3). La somma rank2 H₁ + rank1 R₁ è saturata. Pertanto H₁ e R₁ hanno gambe in (O₁+⟨l⟩) e (I₁+⟨r⟩); (w) sta nell'intersezione dei due, nonzero.

### Se y≠0
Il covettore f compare solo a destra, nel termine r, quindi per stare nell'intersezione w non può usare r. (w) appartiene così a (I₁cap(O₁+⟨l⟩)), che è nonzero soltanto se l è la pura coordinata b=21; allora anche w∥b. Nel ciclo corretto 12,23,31, la tripla binaria e il cubo corretto si annullano perché manca b. Per R₁, le sole coppie consecutive possibili sono 12→23, essendo il supporto sinistro (langle a,c,bangle). Ma la colonna e=23 di A ha solo la riga b (solo da q), e quella di H₁ ha solo la riga w∥b (il solo contributo è w⊗u, poiché w non vede e). La colonna e di R₁ non può dunque vedere la riga a=12. Tutti i contributi zero, contraddizione.

### Se y=0
Il supporto sinistro (O₁+⟨l⟩) non vede f, e il destro (I₁+⟨r_a⟩) non vede f e non vede c. Sul ciclo corretto 13,32,21 le forme della tripla binaria e il cubo corretto non vedono f, quindi zero. R₁ non può usare 13→32 (colonna assente), 32→21 (riga assente) né 21→13 (colonna assente). Contraddizione.

Il teorema binario è quindi completo nel perimetro indicato.
