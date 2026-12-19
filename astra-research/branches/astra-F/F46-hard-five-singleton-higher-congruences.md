# FMM-F46. Congruenze superiori nel profilo singleton hard-five

**Ambito:** vincoli necessari nel chart intero saturo 11³ di F38; non un lift a rango48. I tre covettori esterni puri di rango uno sono stati sollevati nel chart intero mediante le maschere 0/1 1536,256,1024: riducendo modulo 2 si ritrova il trasporto F39. Ognuna delle tre contrazioni singole colpisce sui cinque addendi vecchi esattamente il proprio addendo con coefficiente ±1 e gli altri con coefficiente zero. Le tre doppie contrazioni del **bersaglio intero completo** sono esattamente zero; il programma lo verifica su tutte le 11 coordinate di ciascuna.

Se due modi A,B sono singleton in un ipotetico schema a 21, chiamiamo i,j i rispettivi addendi, necessariamente distinti. Tutti gli altri prodotti hanno valutazioni A e B pari. Negli addendi i,j la valutazione sull'altro modo è pari e i due fattori trasversali C sono indipendenti mod2 (sono quelli di due vecchi addendi distinti). Contraendo modulo4 e dividendo per2, il fatto che il bersaglio sia zero impone che **entrambe le valutazioni incrociate siano divisibili per4**, non solo per2.

Al passo successivo, modulo8, la doppia contrazione divisa per4 di tutti gli addendi tranne i,j è determinata dalle due cifre alte modulo4: si moltiplicano le parità di q_A(a_k)/2 e q_B(b_k)/2, poi si pesa il fattore C mod2. Il contributo sconosciuto di i,j vive nello span delle due direzioni trasversali note, perciò l'immagine di questa somma nel quoziente trasversale deve essere nulla. Il codice impone 9 equazioni indipendenti di annullatore per ogni coppia stretta.

Se tutti e tre i modi sono singleton, modulo16 i tre addendi nominati danno contributo zero alla tripla contrazione (1×4×4 divide16). Negli altri, la contrazione tripla dopo divisione per8 ha parità pari alla somma dei prodotti delle tre cifre alte modulo4. È quindi imposta un'altra equazione, cubica su queste cifre.

    python3 -B rank48-public/residual_release5_exact_integral_sat.py --f39 --outer-profile 7 --focus4 --high-slices

Questo attiva i vincoli e tutte le equazioni mod4 nelle 431 coordinate delle tre fette coordinate contenenti i covettori. L'esecuzione limitata è un tentativo di ricerca: soltanto un testimone integrale verificato o un certificato di impossibilità può chiudere un caso.
