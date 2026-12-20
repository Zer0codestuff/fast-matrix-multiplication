# C878 · Il controprofilo reale C877 non solleva: minore di tensore completo 78×78

Un controllo esatto su **un esempio soltanto**, non un'esclusione parametrica. Realizzo geometricamente i dati algebrici di C877 (J2 non grafico scalar, fase0, d=−7/2, n=m=−2). Uso R in coordinate (diagonale, upper, lower), \(G_R(x,x)=2x_0^2+2x_1x_2\). Sia \(t=\sqrt{231}\), \(\rho=(38+3t)/252\), \(w=\sqrt{1/(6\rho)}\). Prendo
\[
  k_R=(0,-3,1),\quad l_R=(3\sqrt{77}/5,-48/5,16/5),\quad
  v_R^\#=(0,3w,w).
\]
Il loro Gram ha le norme −6,−6,1/ρ, cross −96/5 e gli altri cross zero. Fuori R, \(k_X=(1,0)\), \(l_Y=(126/5,0)\), \(v_X=(0,1/[\rho(1-d^{-1})])\), \(v_Y=(0,-1)\). Metto \(h_K=B^t k,\ h_L=B l\). Questi e v determinano in univoca forma U,T con
\[
       h_K=-6U-6T-2v,\qquad h_L=-6U+6T-2v .
\]
I vettori r,s interni si ottengono imponendo le due coppie di proiezione del log C877 su (k_R,l_R), oltre \(v(r)=v(s)=1\), cioè aggiungendo a entrambe \(ρ v_R^\#\). Quindi f,g si ricostruiscono con le formule C872/C873. I blocchi inversi sono esattamente \(U_B^t B^{-1}U_A=C^{-1}\): sul centrato dalle due relazioni h/v e Gram + parte esterna; su f/g dalle proiezioni interne r,s e dal Gram di C877. Il caso è un pilot di slice e di cubicità su K,L, non una formula dell'intero prodotto.

## Verifica di lift più permissiva di un algoritmo

Per B−H di rank3, gli spazi delle a,b P-only sono forzati come col e row (C867). Concedo **qualunque** tensore in \(A_P\otimes B_P\otimes D^*\), senza obbligo di rango 3, e poi lo ciclicizzo. Ci sono 3·3·7=63 colonne di incognite. Aggiungo 14 colonne delle due dyadi Q pure e dei loro centri del tutto liberi in D*. Confronto tutte le 343 entrate del tensore fisico tr(ABC), dopo sottrazione della tripla+binaria raw con l'orientazione di C825/C827. L'incompatibilità in questo spazio più permissivo impedisce una formula nel pilot.

Script fmm_C878_full_tensor_pilot_modular.py. Modulo 13 le radici si specializzano a \(\sqrt{77}=5,\ t=6,\ w=2\); i denominatori sono tutti nonzero. L'estensione algebrica qui scelta ha effettivamente questa riduzione: 77 e 231 hanno classi quadrate indipendenti in Q; \(w^2=42/(38+3t)\) ha norma −1764/635 in Q(t), quindi non è un quadrato né lo è se diviso per 77 (la relativa norma resta negativa). Resta quindi nonquadrato anche in Q(t,√77). Le due estensioni quadratiche e il terzo radicale hanno le equazioni indicate, senza ulteriori relazioni incompatibili con i residui. Considero il sottanello con le sole inversioni impiegate.

La base modulare degli spazi row/col di B−H, ottenuta con operazioni valide modulo 13, si può sollevare scegliendo le medesime combinazioni delle righe/colonne esatte con coefficienti nell'anello locale: è indipendente già ridotta, e il rango esatto è 3. Le 77 colonne di correzione hanno rank77 modulo 13. Aggiungendo la colonna residua, un minore 78×78 ha determinante **nonzero** (il log salva gli indici e il residuo). Il medesimo minore in caratteristica zero è dunque nonzero; dato che le correzioni hanno al massimo 77 colonne, il residuo non appartiene alla loro immagine neppure sopra ℂ. Questo è diverso da un semplice confronto di ranghi modulari con possibile calo del rango delle colonne.

Conclusione: il pilot algebrico compatibile con i soli Gram/cubiche C877 è realmente incompatibile con il tensore, anche rilassando il rango delle tre ordinarie. Nessun risultato globale e nessuna esclusione di altri parametri. Il prossimo obiettivo è sostituire il minore puntuale con una condizione parametrica piccola (ideale di pochi momenti) lungo le carte scalar.
