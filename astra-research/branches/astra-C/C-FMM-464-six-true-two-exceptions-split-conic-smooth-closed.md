# C464 · Chiusura e2 split h_out=1 per sei nodi distinti su conica liscia

Assunzioni C463 (il rango dei quadrati è 5, h_out=1), stessa notazione. Per **ogni** tipo di eccezioni la correzione di sole medie sulle slice F×D×D ha la forma `G(f) w²` con una sola deviazione w comune, perché tutti gli output fuori F sono lungo una retta. I due aggiornamenti eccezionali separati hanno rispettivamente nodo λ,μ (distinti). Ordinarie quattro.

## Almeno un nodo eccezionale è un asse

Sia f₀ nonzero con λ(f₀)=μ(f₀)=0. Se λ,μ non fossero assi, la loro corda nella conica liscia non potrebbe contenere alcuno dei tre assi: la conica contiene già i due punti λ,μ e una retta ne ha al più due. Dunque f₀ ha tutte tre coordinate nonzero e la vera slice β_{f₀} ha rango6. Gli aggiornamenti eccezionali si spengono, la variance delle medie ha rango≤1. Quindi la slice ordinaria ha rango≥5, impossibile.

Due binarie erano già escluse C463. Se una binaria e una tripla, i cinque nodi visibili non sono assi, dunque **il nodo binario è l'asse**. C463 dà G proporzionale alla direzione di questo asse. Se due triple, si sa già da C463 che fra i sei nodi c'è al più un asse, che deve quindi essere uno dei due nodi tripli. Mostro ora che anche qui G è proporzionale precisamente a quell'asse.

## Due triple: variance sulla retta dell'unico asse

Sia a il parametro del nodo che coincide con un asse, U(t) il prodotto dei cinque fattori dei nodi nonassi, V=(t−a)U, P(t) il prodotto dei tre fattori degli assi. Nell'identità cubica centrale riunisci i due coefficienti sul punto a. L'unione dei punti è di otto punti distinti, lungo curva normale razionale di grado6. Nessun coefficiente aggregato può annullarsi poiché altrimenti fino a sette punti distinti sarebbero dipendenti. Dunque i pesi γ_i per i cinque nodi nonassi sono multiplo comune di `1/(U'(t_i)P(t_i))`; al nodo a il peso visibile può anche differire dal coefficiente aggregato. I coefficienti esterni ρ_i sono ancora esattamente a scala `1/V'(t_i)`. Il contributo a G dai cinque punti nonassi è a scala il residuo doppio di C463 con b=a, ossia `−(P/U)'(a) λ(a)−(P/U)(a) λ'(a)`. Qui P(a)=0. L'eventuale contributo ulteriore del nodo a è anch'esso multiplo di λ(a). Perciò G proporzionale allo stesso asse.

## Chiusura comune

Poni l'asse aggiornato P₁, e l'altro nodo eccezionale μ nonasse (in una conica liscia apolare una coordinata zero implicherebbe uno degli altri due assi: quella retta contiene già due assi). Ora f₀ puro ha rango4: usa entrambi i vertici 2,3 e si annullano anche le medie perché G è direzione P₁. Quindi K=O₁, L=I₁ (come vettori) e tutte le ordinarie hanno questi kernel. L'altra eccezione è una tripla centrata, con H_μ di rango2 e supporto comune U. Per le slice 2/3 le relazioni sui kernel, usando μ₂,μ₃≠0, danno H_μ(O₁,·)=H_μ(·,I₁)=0 e quindi U annulla entrambi O₁,I₁. Nel blocco della slice P₁, la sola correzione rimasta sugli argomenti O₁,I₁ viene dall'eccezione asse e dalla variance lungo w: si esige zero su O₁×O₁,I₁×I₁ e il rango2 di β₁ su O₁×I₁. Questo è impossibile per l'argomento dei blocchi quadrati C462: per binaria il correttivo ha forma `u⊗w+w⊗v+κ w²` (l'uscita binaria è nel quoziente lungo w, la sua gamba inattiva non ha parte su F perché binaria); per tripla è ciclica centrata + κw². Nei due casi zero sui quadrati forza rank≤1 sul misto. In quest'ultimo caso il lemma non richiede che κw² venga da un singolo cubo ripetuto; può essere l'intera correzione delle medie appena dimostrata.

**Conclusione:** nessuna decomposizione p6+≤4 con tutte sei vere attive, e2, F split, h_out=1, sei nodi centrali distinti di quadrati rango5 sulla loro conica liscia. Restano conica singolare, meno nodi distinti o rango inferiore dei quadrati e altri difetti.
