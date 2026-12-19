# C-FMM-176 · Prime riduzioni dei sei slot ciclici; normale del bordo tutto trace-active

Consideriamo rank≤22 ciclico esterno con 6 orbite e al più 4 cubi. Nulla qui conclude il caso generale.

- Due wedge nulli sono impossibili: i quattro wedge nonnulli verrebbero dal template minimo traceless; i due slot binari contribuiscono al più rango4 alla slice al centro, e altri quattro cubi non raggiungono rango9.
- Con un wedge nullo, i cinque wedge nonnulli devono avere precisamente due attivi (la prova wedge-only C147 vale indipendentemente dal numero di cubi). I due scindono uno slot tetraedrale, il binario nullo deve essere trace-active, e la somma delle loro slice più la slice binaria deve avere rango≥5. Tutto il contributo attivo sta nello span di al più sei forme.
- Con sei wedge nonnulli, occorrono almeno tre wedge attivi. Infatti m=1 non può dare contrazione totale nulla, e per m=2 i due piani traceless coincidono, perciò l'immagine comune delle slice occupa al più dimensione4 (due traceless più due trace-active), insufficiente con altri quattro cubi. Per m=3 i tre piani hanno span di dimensione≤3; se è 3, condividono una retta (i tre bivettori in Λ²D hanno somma nulla). Per m=4 lo span D non può avere dimensione≤2: ann(D) ha dimensione≥6 e la mappa delle contrazioni attive ha rango≤3, dunque un kernel di dimensione≥3 dà contrazioni da soli due wedge inattivi in un supporto ≤6D, contro C100. Per m=5, dim D≥4: altrimenti ann D ha dim≥5 e tutte le sue contrazioni sommano un bivettore su D di rango≤2 e uno su un solo wedge inattivo, quindi rango≤4, impossibile per C100.

## m=6, tutti attivi

Sia w_i=t_i∧d_i, con tr(t_i)=1, d_i semplice traceless e Σd_i=0. Come C147, D=span supp(d_i) ha dim≤6. Se dim≤5, ann D contiene uno spazio ≥3D con tutte le contrazioni di rango≤4 (immagini in D); C100 dà una compressione 3D le cui immagini generano invece sl₃ tutto. Perciò dim D=6 e E=ann D è 2D. Le contrazioni di E sono in Λ²D; equivale a [E,E]=0. **E è una sottalgebra abeliana 2D di sl₃.**

Sopra C, a coniugazione e trasposizione vicino, E ha soltanto quattro possibilità:
1. Cartan diagonale (se un elemento ha tre autovalori distinti);
2. span(diag(1,1,−2), E12) (elemento regolare con blocco 2 e due autovalori distinti);
3. span(N,N²), N=E12+E23 (elemento regolare nilpotente);
4. span(E12,E13), oppure trasposto (nessun elemento regolare).
Nei primi tre casi E coincide col centralizzatore traceless dell'elemento regolare. Nell'ultimo, a C100 ogni sua direzione è un rango minimo Cartan e la retta proiettiva è una retta sulla Segre proiettata, che risale alla Segre poiché la proiezione dal centro è un embedding. Le rette della Segre sono compressioni con uno dei due fattori fisso. Per rango-uno u r^T,u s^T con r,s indipendenti, commutare impone r(u)=s(u)=0 (la parte scalare proiettata non cambia il bracket); quindi la compressione è a quadrato zero.

Il frame di bivettori ammette una normale esatta: scegli un vettore u_i in ciascuno dei sei piani supp d_i, in modo che siano una base di D. Esiste per il criterio dei transversal matroidali: per ogni sottoinsieme J, la proiezione sui |J| piani della Lagrangiana data dalla trasposta delle 12 colonne (u_i,v_i) ha rango almeno |J|, perché la sua intersezione col complemento isotropo ha dimensione≤6−|J|; equivale a dim Σ_{i∈J} supp(d_i)≥|J|. Il criterio si prova per induzione, separando un sottoinsieme stretto a uguaglianza, o altrimenti prendendo un vettore qualsiasi nonzero nel primo piano e passando al quoziente. Ora d_i=u_i∧v_i e v_i=Σ_j A_{ji}u_j. La somma nulla dei d_i dice A simmetrica; le diagonali di A sono arbitrarie. Pertanto 

    omega = Σ_{i<j} A_ij (t_i−t_j)∧u_i∧u_j.

Per h∈E, la matrice della contrazione Cartan è il commutatore del simmetrico A con la diagonale (t_i(h)). Questa parametrizzazione usa esattamente il vincolo di wedge, senza cercare sei spazi 3D indipendenti.

## Seme C173: E diagonale

Nelle coordinate standard, scegli p=(E12,E23,E31), n=(E21,E32,E13), α=(E11−E22,E22−E33,E33−E11). Usa i tre accoppiamenti opposti (p_i,n_i) con peso1, più gli archi (p₁,p₂) e (n₂,n₃) con pesi unità q₀,q₁. Quindi A è simmetrica. Prendi le diagonali di t_{p1},t_{p2},t_{p3} uguali a I/3,I/3,I/3−α₂+α₃ e quelle di t_{n1},t_{n2},t_{n3} a I/3−α₁,I/3−α₂,I/3−α₂. In p_i e n_i aggiungi lo stesso vettore fuori diagonale, rispettivamente (p₃/q₀,0,n₁/q₁). Gli archi opposti danno Σ α_i∧p_i∧n_i; i due archi extra danno p₁∧p₂∧p₃−n₁∧n₂∧n₃. La somma è precisamente Cartan. I sei supporti sono nonnulli, ciascuna t_i ha traccia1. C173 verifica tutti i 729 coefficienti dell'antisimmmetrizzazione e i sei ranghi esatti. È un seme razionale di wedge, **non** una formula di moltiplicazione. Sul seme (q₀,q₁)=(1,1), il pilot C174, anche rilassando le correzioni simmetriche, non trova formula; migliore errore 1,89.
