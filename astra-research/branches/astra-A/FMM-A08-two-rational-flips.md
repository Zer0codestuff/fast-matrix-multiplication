# A08. Esclusione continua di ogni cammino di due flip elementari dal 313 razionale

La conclusione è più ampia della visita finita A04: non esiste una riduzione per dipendenza di coppie di fattori dopo **uno o due flip elementari qualsiasi su Q** a partire da questo certificato. Non basta cambiare le ampiezze dei flip da ±1 a frazioni arbitrarie. Non è un lower bound per il tensore: tre flip, un plus, una sostituzione di rango più alta o altri 313 sono fuori copertura.

Fissa la coppia di fattori proiettata e chiama k il modo non visto. Un flip lungo uno dei due modi visti è un'operazione elementare di colonna invertibile sulla proiezione; non altera né rango né span. L'unico ordine da testare con due modi diversi ha quindi il **secondo** flip lungo k. Se i due modi sono lo stesso, il certificato A07 copre ogni cambiamento di base nei gruppi originari di quel modo.

Per il secondo flip lungo k la proiezione è modificata per rango uno: V → V + μ z (e_p−ρ e_q)^T, dove p,q hanno la stessa direzione nel modo k (con rapporto ρ) e z è il prodotto incrociato dei due fattori non fissi. Se z è fuori dallo span della proiezione, nessun μ fa cadere il rango. Lo span appena prima del secondo flip è lo stesso span originario, essendo rimasto invariato sotto il primo.

1. Un nuovo gruppo può comparire solo a uno dei **30** parametri razionali espliciti del primo flip (equazione di proporzionalità con una direzione presente). Ci sono **1.862** controlli del secondo prodotto incrociato su questi vicini. Tutti escono dallo span con un certificato modulare; nessun controllo dipende dalla ricerca a caso di μ.
2. A parametri diversi, il secondo gruppo era già presente. Se non sovrapposto al primo, il prodotto incrociato è già fuori dallo span A07; se c'è sovrapposizione, al più un termine è in comune, perché il certificato originario non ha due termini doppiamente coincidenti. Per ciascuno dei **14** casi con prodotto incrociato non costante, il residuo in quoziente è affine nella prima ampiezza: z̄₀+λz̄₁. I due vettori sono indipendenti in un campo finito e quindi su Q, oppure, dopo esplicita verifica, l'equazione non dà una membership con λ≠0. Nessun parametro resta.

Riproduzione:
```sh
python3 -B fmm_a08_two_flip_certificate.py ../../../.local/ref/matmul/7x7x9_m313_Q.json new-A08.json
FMM_PRIME=65537 python3 -B fmm_a08_two_flip_certificate.py ../../../.local/ref/matmul/7x7x9_m313_Q.json new-A08-check.json
```
