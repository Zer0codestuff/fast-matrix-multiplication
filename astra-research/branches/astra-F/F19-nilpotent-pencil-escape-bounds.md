# FMM-F19. Pencil nilpotenti: vincoli più forti di fuga dai sottospazi

Ambito: il residuo binario 8×8×8 di F08, equivalenti `201` e `canonical` per F12. Non si presume un rango esatto.

## Lemma lineare

Sia (M_c) una contrazione di rango (k) di un tensore (n\times n\times d). Supponiamo che (M_a) sia invertibile e (M_c M_a^{-1} M_c=0). In qualsiasi fattorizzazione di rango ≤(r), siano (m) i termini che attivano (c). Siano (U,V) gli span dei loro fattori A/B, e (U_0,V_0) le colonne e le righe di (M_c). Per Sylvester,
[
 U_0\subseteq U,\quad V_0\subseteq V,\quad (\dim U-k)+(\dim V-k)\le m-k.
]
Il contributo attivo da togliere a (M_a) si può scrivere come (D_0+D_1) con (D_0\in U_0\otimes V_0) e rango di (D_1\le m-k), usando complementi in (U,V). Si ha (D_0=M_c Z M_c) per qualche (Z), quindi ((M_a^{-1}D_0)^2=0): (M_a-D_0) è invertibile, e la matrice rimasta ha rango ≥(n+k-m). Occorrono dunque almeno (n+k-m) termini inattivi su (c) che attivano (a).

Se una seconda forma (b) ha la stessa proprietà, per inclusione-esclusione almeno (2(n+k)-r-m) termini inattivi attivano sia (a) sia (b), quando questo numero è positivo. Assieme agli (m) attivi, almeno (2(n+k)-r) fattori escono da (ker(c,a)\cup\ker(c,b)).

## Due finestre razionali diagonali più larghe

Per (c=160, a=127, b=4) in C, le condizioni esatte sono (k=4), (n=8). Le finestre sono proprio le riduzioni mod2 dei due sottospazi diagonali saturi: (U_0+U_3) ha annullatori `127,160,223`, (U_1+U_2) ha `4,160,164`, dove qui gli (U_i) sono i quattro spazi C di F18, non gli span A/B del lemma. Almeno **24−r** fattori C escono dalla loro unione, in ogni eventuale fattorizzazione di rango (r\le16). Quindi non bastano quattro termini esterni a queste due finestre, e "uscire dai quattro sottospazi 4D" non era sufficiente.

Le 325 correzioni formali dei gradi 2–7 (F17/F18) giacciono termine per termine nei rispettivi sottospazi diagonali 6D, nonostante le fuoruscite dai 4D nei coefficienti misti. È una proprietà dei getti finiti, non una conclusione su tutte le soluzioni locali.

## Vincolo più forte sul rank15, nei tre modi

Il censimento esatto in ciascun modo trova precisamente tre (c) rank4 circondati da slice invertibili nilpotenti: sono i tre elementi nonzero di un piano. Per ciascuno, 40 forme invertibili danno 20 finestre diverse mod (c). Fra le direzioni inattive, due direzioni eccezionali attivano 16 finestre, ogni altra al più 12. Le tre coppie eccezionali sono disgiunte e annullano tutto il piano. I certificati elencano tutte le forme e i ranghi.

Per un rank15, applicando il lemma alle 20 finestre, se (e_c) è il numero di occorrenze eccezionali e (m_c) gli attivi su (c), allora (e_c\ge 15-2m_c). In un piano di slice tutte invertibili un fattore può ripetersi al più tre volte: se attivo sulla proiezione, le tre contrazioni nonzero che annullano la sua proiezione devono ricevere almeno 24 attivazioni dagli altri fattori, ognuno contribuendo al più due; se inattivo sull'intero piano, può ripetersi al più una volta. Quindi (e_c\le6), e (m_c=4) è impossibile. F14 dà parità pari, perciò (m_c\ge6). Due (m_c=6) richiederebbero almeno sei eccezioni disgiunte dentro l'annullatore comune, ma almeno ((6+6+6)/2=9) fattori ne sono fuori. Per escludere l'uguaglianza, se anche il terzo pesa 6 allora le eccezioni richieste sono nove, mentre al più sei fattori sono interni; se il terzo pesa ≥8, al più cinque sono interni, ancora troppo pochi. Quindi al più un (m_c=6) e almeno **11** fattori lasciano l'annullatore del piano in ciascun modo, con profilo minimo ((6,8,8)).

Replay delle matrici e dei conteggi:
```sh
python3 -B rank48-public/residual_diagonal_pencil_matcomp.py
python3 -B rank48-public/residual_tight_rank4_projectors.py
python3 -B rank48-public/residual_nilpotent_pencil_windows.py
```
