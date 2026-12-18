# C-FMM-68 · Tre supporti della relazione dispari: tutte le 360 estensioni unitarie HK escluse

Dopo C65, si mantiene una sola involuzione interna su (M_3) (A neutro, B e C divisi (2+1)), firma 10 coppie e 2 fissi. Non è il teorema Klein C62 e non si esclude qui la firma in generale.

## Famiglia effettivamente esclusa

Prendi una delle tre formule esatte a 11 per (M_{3,2,2}) nella collezione locale mostrata dai digest di `C-FMM-67-HK-three-circuit.json`. Estendila con un dodicesimo prodotto bilineare esterno (A_i\otimes C_i + A_j\otimes C_j), quando i due vecchi prodotti condividono una direzione in (A) o (C) (si assorbe la proporzionalità esatta). Le tre colonne sono in una relazione con tutti i coefficienti nonzero, e tutte e tre sono coppie; scegli i due fissi arbitrariamente fra le altre nove. Ci sono 10 provenienze/circuiti × 36 scelte (non si pretende che tutte siano inequivalenti). Per tutte **360** si verifica prima il prefisso esatto: 180 coefficienti di grado 000 + 9 del prodotto scalare dispari-dispari. Per tutte **360**, nessun completamento dei due blocchi misti può arrivare a una decomposizione di lunghezza 22 su \\(\\mathbb C\\). I due fissi non possono apparire nei blocchi misti, dunque l'esclusione non assume valori dei loro fattori dispari né di (Y_{00}) oltre al supporto della relazione. Vale anche sulle orbite per il cambio di base naturale dei tre vertici che preserva l'involuzione, perché i tagli sono tensoriali.

## Vincolo esatto

Scrivi (a_i,c_i\) per i fattori pari esterni delle dieci coppie, (p_i,q_i\) per quelli dispari, e (u_i,v_i\in K^2\) per i due blocchi misti del fattore centrale (Y). Assorbi il 2 di ogni coppia in (Y). Sia (J) il supporto di tre coppie della relazione nella coordinata centrale dispari-dispari (y_{33}). L'identità dispari (sum_{i\in J} t_i p_i q_i^T=I_3\) implica che ciascuno dei due insiemi ({p_i:i\in J}) e ({q_i:i\in J}) è una base.

Per ogni covettore (alpha) sul lato (a), sia (S) il supporto esatto di (lambda_i=\alpha(a_i)) e (r) il rango di (alpha) risagomato (3×2). I due blocchi misti danno (sum_{i\in S}\lambda_iq_i u_i^T=M(\alpha),\;sum_{i\in S}\lambda_i q_i v_i^T=0) (eventualmente trasponi (M)). Quindi
[
\operatorname{rk} U_S\ge r,\qquad
\operatorname{rk} V_S\le |S|-\max(r,|S\cap J|).
]
Il secondo vincolo usa (lambda_i\ne0) su (S), per cui il rango di (Q_S\operatorname{diag}(\lambda)) è almeno sia (r) sia il numero di elementi indipendenti di (J\cap S\). Contrarre sul lato (c) (risagomato come ((3,2)) tramite trasposizione) scambia (U,V). Si calcola lo spazio dei covettori che annullano il complemento di (S). Sul campo infinito, se ogni colonna di (S) è nonnulla su quello spazio e qualche minore di rango massimo non vi si annulla identicamente, si può avere simultaneamente il supporto esatto e il rango massimo. Il rango è al più 2: per decidere se un minore quadratico è nonzero basta valutarlo sui vettori di una base e sulle loro somme a coppie.

I soli dati rimanenti sono attività e coincidenze di rette nei due fattori misti 2D; i vincoli sono necessari, non sufficienti per una decomposizione. La verifica Z3 ritorna UNSAT per 360/360, non timeout. Come controllo positivo indipendente dalla scelta di tre supporti, la versione senza (J) accetta esattamente supporti e coincidenze di retta delle parti miste della formula verificata di Laderman con 10 coppie e 3 fissi. 67 delle 360 istanze sono già impossibili perché le colonne pari delle coppie non generano una delle due dimensioni 6; le altre richiedono i vincoli di rango e collinearità. I numeri non escludono una combinazione a parametro diverso né un altro algoritmo ottimo a 11 o un circuito più lungo.

**Riproduzione:** `fmm_involution_hk_circuit.py --starts 0 --out C-FMM-67-HK-three-circuit.json`, `fmm_involution_hk_support.py --anchor --out C-FMM-68-HK-three-circuit-anchor23.json`, `fmm_involution_hk_support.py --start 0 --cases 180 --out FILE_0` e analogo con `--start 180`. I due output SMT originali sono `C-FMM-68-HK-three-circuit-support-{0,1}.json`. Il programma aggiornato genera anche un secondo controllo con codifica bitmask + union-find; ciascun lato enumera al più (2^{10}) supporti. 
