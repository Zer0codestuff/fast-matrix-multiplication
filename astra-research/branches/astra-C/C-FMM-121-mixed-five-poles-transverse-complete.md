# C-FMM-121 · Chiusa l'orbita W primitiva sotto due cubi più profondi

C117 riduceva il caso di cinque poli misti (un'orbita ciclica più due cubi) con entrambi i cubi all'ordine k>j dell'orbita e residuo dell'orbita con due direzioni uguali e una distinta. Il solo residuo possibile è ora **escluso esattamente**. Restano distinti i casi in cui il residuo dell'orbita ha tre direzioni uguali, o in cui al livello più profondo compaiono l'orbita e un cubo. L'uguaglianza di tutti gli ordini è già impossibile C116.

## Dal residuo al radicale della slice centrale

Usiamo il calcolo locale C117. Compatibilmente con le quattro orbite wedge, il cluster polare riduce in F2 alla somma

    O(P,D,U) + Alt(D,B,U) + W(D,D,C) + H(D,U),

dove O è la somma ciclica, Alt è la somma completa delle sei permutazioni, W è la somma ciclica di una tripla con due fattori uguali, H è una cubica simmetrica arbitraria del piano, e D,U,P sono i tre fattori traceless di una delle quattro orbite wedge normalizzate. Il confronto diagonale al centro forza tr(C)=0 (C117). I cubi regolari sono otto e le altre tre orbite traceless. Per raggiungere il rango9 centrale serve tr(B)=1. La slice centrale del cluster è allora D⊗U+U⊗D.

Se tr(DU)=0, sottrarre quella slice da B0=tr(YZ) lascia rango9 (l'endomorfismo correttivo ha quadrato zero), impossibile con otto cubi. Se tr(DU)=1, l'endomorfismo correttivo è il proiettore di rango2, e la slice residua ha rango7, con radicale generato da D♯,U♯ (i duali per la traccia). Il numero di cubi regolari a traccia1 è dispari: valutando B_res(I,I) si ottiene ancora 1 e ogni cubo a traccia1 contribuisce 1. Ne restano dunque esattamente sette trace-active e un cubo tracefree f, eventualmente nullo. Poiché i sette trace-active danno rango7 nella slice, i loro fattori devono tutti annullare il suo radicale, e quindi l'intero tensore residuo dopo sottrazione di f³ deve annullare D♯ e U♯ in un qualunque modo.

## Enumerazione finita

Per la diagonale quadratica si usa C108: F=tr((Y²+Y)·)+somma delle quattro diagonali cicliche. Alt non ha diagonale quadratica, ma al centro sottrae D⊗U+U⊗D. L'esistenza delle altre parti impone

    F(Y) = D(Y) C + M(Y) + f(Y) f,

dove M appartiene a span(D,U)⊗span(D,U). Perciò rank(F)≤3. Proiettando il primo fattore al quoziente per span(D,U), ogni contributo superstite di F viene da f⊗f e determina f (un vettore nonzero nel residuo di tale proiezione è proprio f). Se il residuo è nullo, f può soltanto stare in span(D,U); si provano i quattro valori possibili. Dopo avere sottratto f⊗f, si ricavano C a meno del piano e H(D,U) esattamente: eventuali componenti di C nel piano si assorbono in H. Non si perde alcuna scelta.

L'enumerazione scansiona i 614.656 template diagonali: 9.436 sono di rango≤3. Scegliendo quale orbita è polare, le sue direzioni D,U e il candidato f, restano 768 casi lineari. Per ciascuno dei 16 ordini completi delle quattro orbite, si verifica se un Alt(D,B,U) con tr(B)=1 cancella i due residui nelle contrazioni D♯ e U♯. Si provano in tutto 12.288 test orientati e si ottiene **nessun candidato** già al radicale, senza risolvere i sette cubi. La funzione lookup calcola i due residui esatti per tutti i B a traccia1, così il controllo è esaustivo. Niente floating point, dati sperimentali o assunzioni sugli ordini dei denominatori oltre al sottocaso dichiarato.

**Riproduzione:** fmm_binary_cyclic_five_mixed_transverse.py → C-FMM-121-F2-five-polar-mixed-transverse-fast.json.
