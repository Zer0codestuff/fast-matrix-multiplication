# F66 — Ancoraggio produttivo esatto per i gadget locali a quota tre

Contesto: la frontiera C5 con 10 vecchi addendi sostituiti da 11
al più nei supporti concisi, dopo unicità del minimo 10. Questa
nota riguarda l'enumerazione **binaria** dei gadget disgiunti,
usata poi come condizione necessaria separata per il lift intero.
Non identifica una soluzione intera o un bound globale.

Fissato un modo di dimensione c=8, sia S il fascio delle sue
matrici slice, visto in un prodotto matriciale 7×8 o 8×8.
I dyad di una soluzione locale genuina a 11 sono linearmente
indipendenti (altrimenti una base più corta darebbe il minimo 10
e la sostituzione è uno split); quindi il loro pairspan è una
estensione a quota tre di S. Tutti i dyad in questa estensione
sono raccolti per coset di S, nei sette punti di un Fano e nello
zero. Sia Z lo span dei dyad permessi nel coset zero. Si chiama
produttivo un coset nonzero quando le differenze dei suoi dyad
non sono tutte in Z.

## Perché il nuovo ancoraggio è completo

Se nessun coset è produttivo, tutto il pairspan disponibile è
generato da Z e da un rappresentante per punto occupato. Di
conseguenza deve valere dim(Z)+7 ≥ 11. Il caso dim(Z)<4 è
immediatamente impossibile. Se dim(Z)=4 servono tutti i sette
punti occupati, e i rappresentanti mod Z sono indipendenti
(dimensione 7). Le relazioni in quota tre fra tali rappresentanti
sono il nucleo del codice di Hamming binario [7,4,3] e danno un
isomorfismo del suo spazio di dimensione 4 con S/Z. Le sette
parole di peso 3 sono le rette, e costituiscono la classe affine
dispari di dimensione 3 priva della parola di peso 7. Le sette
parole pari nonnulle hanno tutte peso 4. Perciò in S/Z deve
esistere un iperpiano lineare i cui sette elementi nonnulli hanno
un rappresentante di rango matriciale ≤4; almeno sette delle
otto classi nell'altro coset devono ammettere un rappresentante
di rango ≤3. Il filtro verifica direttamente tutti i 15
iperpiani e la massima riduzione attuabile sommando Z; non
suppone che questa condizione necessaria basti.

Quando il filtro impone un produttivo, ogni configurazione con
almeno cinque punti occupati contiene una retta che passa per
esso (i sei altri punti sono disposti a tre coppie, delle quali
almeno una è completa). Dato un dyad legale p nel punto
produttivo, tutte le sue adiacenze sono enumerabili esattamente:
si provano w∈S e si fattorizza p+w quale somma di due dyad
legali; se il rango supera due non vi sono fattorizzazioni.
Una matrice di rango due ha esattamente tre fattorizzazioni
non ordinate su F2; rango uno si tratta condividendo
uno dei due fattori. Queste liste esplicite rimpiazzano
l'atlante globale di tutte le rette. Fissata la retta, tra i
quattro punti dell'unico coset esterno nel piano ne servono
almeno due attivi; la loro differenza è uno dei tre punti
della retta. Dunque un'adiacenza a un punto di retta ritrova
quel coset. Canonizzazione per minimo produttivo, minima
retta ammissibile attraversante e minimo algebrico del coset.
I rami a non più di quattro punti restano nell'enumeratore
precedente, che usa direttamente la capacità (F63). Quando
l'ancora produttiva non è obbligata si usa la scansione
completa precedente: non viene eliminato alcun caso.

## Certificati riproducibili

    cd class-seeds/arbitrary-single
    clang++ -O3 -std=c++17 deep_local_fano_productive_anchor.cpp \
      -o deep_local_fano_productive_anchor.run
    python3 -B deep_local_fano_productive_replay.py plant
    python3 -B deep_local_fano_productive_replay.py 922:2 1044:2 925:2
    python3 -B deep_n10_C5_fano_queue.py --unfiltered --only-mandatory \
      --engine deep_local_fano_productive_anchor.run --seconds 120
    python3 -B deep_n10_C5_checkpoint.py

Il controllo a sei piante confronta le liste complete dei modelli
in entrambe le implementazioni, verificandoli per coefficienti,
e recupera la pianta anche nel ramo ancorato. Le tre forme C5
922/1044/925, che erano rimaste in timeout, vengono escluse in
circa cinque secondi ciascuna nel modo 2; 2.100 maschere prima
dell'unione con gli altri certificati. La coda usa qui tutte le
direzioni legali (quindi nessuna esclusione dipende da
un'ulteriore schermatura di Koszul). Al checkpoint spettrale
preliminare, per 912 dei 947 tipi ancora pendenti esisteva un
modo di dimensione 8 che rendeva l'ancora obbligatoria
(39.996 maschere su 42.120); le restanti 2.124 maschere
restano trattabili con l'enumerazione generale, non sono escluse
da questo solo test.

Secondo taglio (05:38 CET): se la retta e il blocco zero spaziati
insieme hanno rango b con b+4<11, almeno un produttivo è
obbligatorio anche **fuori** dalla retta. Esso è adiacente nel
coset esterno ad almeno un altro punto attivo, attraverso una
delle tre direzioni della retta. Si possono quindi iniziare le
coppie esterne solo dai produttivi, lasciando intatta la
canonizzazione per coset. Nei tipi C5 922/925 questo riduce
le sonde esterne da circa 8,87 milioni a 1,57 milioni e
dà tempi di replay intorno a 2,1 s. Le liste complete dei modelli
delle sei piante restano identiche alla versione generale.

## Caso senza alcun produttivo: rette con immagine nonzero

Il ramo generale non richiede più costruire tutte le rette
sottili. Per qualunque sottoinsieme di almeno cinque punti del
Fano, le relazioni lineari fra le sue etichette sono generate
dalle rette interamente contenute nel sottoinsieme. Questa
proprietà finita (p−3 dimensioni) è ricontrollata esplicitamente
per tutte le 29 occupazioni di grandezza 5, 6 o 7.

Se un frame non contiene alcun produttivo, la somma delle tre
matrici rank1 di una sua retta ha immagine ben definita in S/Z,
indipendente dai rappresentanti per i suoi tre bucket. Per
riempire il pairspan, queste immagini devono generare S/Z.
Quando S≠Z, almeno una retta ha quindi immagine **nonzero**.
Si enumerano tutte le sue possibili somme in S di rango ≤3
fuori Z e le fattorizzazioni in tre dyad, poi l'unico coset
esterno con almeno due punti attivi per adiacenza. Il caso con
un produttivo viene trattato separatamente tramite il minimo
produttivo e la minima retta che lo attraversa, come sopra.
Il ramo a quattro o meno punti non cambia.

`deep_local_fano_signal_anchor.cpp` sottopone questa distinzione
alle sei piante comparate (liste esatte complete, inclusi
modelli senza produttivo), più replay negativi. Nel tipo AT47
3309, che era in timeout a 120 s, il ramo conserva solo 3.049
rette ancorate a produttivi e 1.338 rette segnale senza
produttivi; **zero** gadget disgiunti in circa 2 s, 684 maschere
AT47 escluse prima dell'unione con gli altri certificati.

    clang++ -O3 -std=c++17 deep_local_fano_signal_anchor.cpp \
      -o deep_local_fano_signal_anchor.run
    python3 -B deep_local_fano_signal_replay.py plant
    python3 -B deep_n10_C5_fano_queue.py --name AT47 --unfiltered \
      --prefer-productive --engine deep_local_fano_signal_anchor.run \
      --seconds 105 --pick 3309
