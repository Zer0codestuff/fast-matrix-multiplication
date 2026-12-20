# C578 · Si elimina l'ipotesi di traccia nondegenere su F: rimane un solo regime di collisione

Nei lemmi C573/C574/C575/C576/C577, **non serve** scegliere il complemento all'ortogonale di F, né assumere che la traccia su F sia nondegenere. Si scelga invece un qualsiasi `J∈G\F` diagonale, e si lavori su `D'=D0⊕⟨J⟩`, un complemento di F in M₃ in ogni caso. Le gambe ordinarie a,b e tutti i Fourier annullano F per la normale di C326: la restrizione al nuovo complemento conserva tutti i loro ranghi, la loro indipendenza e le proprietà di kernel usate. I pesi g_j(f) per f∈F non sono cambiati.

Controllo dei passi dipendenti dal complemento:

- M_f, dopo i tre medi, si separa sempre su D0 e J (J diagonale, D0 offdiagonale, medi diagonali), e M_f|G² annulla F da un lato per il matching a due ingressi F. Quindi lo scalare δ(f)=M_f(J,J) è sempre la direzione rimanente. L'argomento «δ≡0 ⇒ nodi spettrali» usa soltanto G=F+⟨J⟩ e il pairing invertibile su **G intero**, non su F.
- C573/C574 usano l'invertibilità su D0 delle isolanti, uguaglianze di supporti via il pairing su D0 e la coniugazione che fissa J. Il blocco J è una coordinata scalare separata sia per i pairing residui sia per il sollevamento, senza alcuna condizione su tr(F J).
- C575/C576, nodi spettrali, usano che tutti i medi coprono il tensore diagonale **su G intero**, così M_f annulla J, e che J è diagonale quando si sollevano le radici. Una differenza di funzioni spettrali che si annulla su F ma non su G non può annullarsi su J. Nella riduzione a C333, quando tutte le gambe interessate annullano F e J, esse annullano G indipendentemente da come il complemento sia scelto.
- C577, un nodo condiviso: il proiettore E_aa non è in F (una funzione affine sui tre valori distinti non può annullarne due senza annullare il terzo). Il covettore J^* dello scarto su G dunque lo vede e il ragionamento δ(A)=0 resta valido. Tutti gli altri passi nel core usano solo J diagonale e gli isolanti che lo fissano per coniugazione.

**Conclusione:** in tutto il profilo diagonale F2 nonalgebra p7 e2+cubo, ormai l'unico residuo è C574/C570: entrambe isolanti invertibili, spettro di coniugazione γ{1,ω,ω²} e piani proiettati nei cicli reciproci, almeno una retta genuinamente mista. Inoltre nel residuo la traccia su F è automaticamente nondegenere: la normalizzazione C570 dà autovalori radici di `x³+3u x²+3x+u`, dove `u≠±1`, e `tr(A²)−tr(A)^2/3=6(u²−1)≠0`. Quindi la classe trace-degenere è tutta esclusa.

Per R con tre autovalori reali, il residuo non esiste; con A reale non split (una coppia complessa) non è escluso da questo argomento. Le altre classi del rango22 restano separate.
