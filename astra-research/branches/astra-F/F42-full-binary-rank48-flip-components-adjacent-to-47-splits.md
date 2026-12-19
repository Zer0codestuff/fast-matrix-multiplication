# FMM-F42. Intere componenti di flip binario a 48 dopo gli split rank47 escluse modulo 4

**Teorema computazionale, ambito fissato.** Partiamo da AT47, KM47, C3, C4 o C5, scindiamo un solo addendo rank-one, poi permettiamo un numero arbitrario di flip binari a fattore condiviso mantenendo esattamente 48 addendi nonnulli e distinti. Nessun punto in nessuna componente così ottenuta ammette un lift modulo 4. In particolare non ammette un algoritmo integrale con quello scheletro binario. Non si presume che questi seed esauriscano le decomposizioni di rango 47 o che tutte le decomposizioni binarie a 48 siano raggiungibili. Non si ammette un passaggio intermedio a 49 in questo teorema.

## Copertura esatta del grafo

In ogni seed ciascuno dei tre modi ha 47 fattori distinti; dunque gli addendi vecchi non hanno coppie flippabili fra loro. In uno split del fattore c nel modo f in d e c+d, i due addendi nuovi condividono gli altri due modi. Un flip tra loro annulla un termine ed esce dal grafo a 48. Un flip con un vecchio addendo può avvenire solo se d o c+d coincidono con un fattore vecchio del modo f. Tutti gli split senza questa incidenza sono quindi isolati e già esclusi da F41. Gli split con incidenza si generano in modo esaustivo selezionando il modo, il termine da dividere e un altro addendo da cui scegliere d. Si normalizza ciascuno stato con il multiset ordinato dei 48 tripli di maschere. Un flip su due fattori uguali ha esattamente due orientamenti algebrici; il programma visita entrambi e scarta al confine soltanto i termini nulli. Ogni stato rimasto conserva 48 tripli distinti, controllati in esecuzione. La visita termina solo a frontiera vuota per questi risultati.

| Seed | Split iniziali con incidenza | Stati a 48 visitati | Livello della frontiera vuota | Superstiti compressi | Lift mod4 |
|---|---:|---:|---:|---:|---:|
| AT47 | 6.321 | 19.050 | 9 | 0 | 0 |
| KM47 | 6.336 | 15.351 | 7 | 0 | 0 |
| C3 | 6.327 | 16.123 | 12 | 15 | 0 |
| C4 | 6.339 | 17.988 | 9 | 0 | 0 |
| C5 | 6.333 | 14.595 | 5 | 0 | 0 |
| Somma per seed | 31.656 | 83.107 | | 15 | 0 |

## Trasporto del carry lungo i flip

Su Z il flip di due addendi con fattore comune a è l'identità
    a⊗b₁⊗c₁ + a⊗b₂⊗c₂ = a⊗(b₁−b₂)⊗c₁ + a⊗b₂⊗(c₂+c₁).
La scelta 0/1 dei due addendi prima del flip ha il fattore a identico, quindi si usa l'identità esatta senza alcuna divisione. Il ripristino delle cifre 0/1 dopo il flip cambia il carry mod2 solo nello span jacobiano del nuovo stato. Lo Jacobiano nuovo è contenuto nello span del precedente più la linea tensoriale con il modo condiviso libero e gli altri due fissati a b₂ e c₁. Le derivate nei modi B e C sono già nello span precedente, perché si producono somme o differenze dei fattori precedenti; le derivate nel modo A guadagnano proprio quella linea. Anche lo split aggiunge solo le linee di derivata con il nuovo fattore d, e si può fare preservando esattamente il tensore intero della baseline.

Per concatenazione, il carry originario è congruente al carry di ciascun endpoint modulo lo span dello Jacobiano originario e di tutte le linee aggiunte sul cammino scelto; lo stesso span include lo Jacobiano dell'endpoint. Per escludere un lift basta quindi escludere appartenenza persino a questa sovrastima. Si proietta nella dimensione 160 usando funzionali duali che annullano lo Jacobiano originario. Il filtro conserva tutti i possibili lift; sui 15 superstiti C3 verifica poi il vero carry su tutte le 4.096 coordinate mediante lo Jacobiano dell'endpoint. Nessun superstite. Il dedup conserva un solo cammino per stato: qualsiasi cammino dà una sovrastima valida.

## Replay

    cd astra-research/branches/astra-F
    for n in AT47 KM47 C3 C4 C5; do
      python3 -B class-seeds/arbitrary-single/split_incident_flip.py "$n"
      python3 -B class-seeds/arbitrary-single/split_two_flips.py "$n"
      python3 -B class-seeds/arbitrary-single/split_flip_component.py "$n" --depth 32 --cap 100000
    done

Ciascuno dei cinque file *_split_flip_component.json ha end=complete, una frontiera finale di dimensione zero e la lista actual_mod4 vuota. I due programmi separati per uno e due flip riproducono il censimento finito dei primi livelli prima della deduplicazione cumulativa.
