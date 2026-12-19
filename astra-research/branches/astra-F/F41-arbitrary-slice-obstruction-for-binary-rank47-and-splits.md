# FMM-F41. Scansione senza vincoli di direzione del lift 47+1

**Risultato verificato per AT47, KM47, C3, C4 e C5.** Sia S una delle cinque decomposizioni binarie rank47 verificate nel progetto. Non esiste un algoritmo a 48 rank-one su ℤ/4ℤ in cui 47 prodotti riducano esattamente agli addendi di S. Non si limitano le direzioni del termine extra e non si restringono i lift dei 47 fattori. Ne segue lo stesso su ℤ e su ℤ₍₂₎. L'esclusione non riguarda tutti gli schemi di rango 48 o algoritmi razionali con denominatori pari.

## Prova e controllo numerico

Si verifica prima per ogni S l'identità di tutte le 4.096 equazioni binarie. Sia (R=(T intero-S_{0/1})/2 mod 2) il carry ottenuto da una qualunque scelta 0/1 per i 47 fattori, e J lo span delle loro 2.256 colonne jacobiane binarie. Il carry di qualsiasi altra baseline integrale congruente differisce per un elemento di J. Se i primi 47 termini riducono a S, il quarantottesimo si annulla modulo 2; almeno un suo fattore è interamente pari. Diviso per 2, il suo contributo modulo 2 è un dyad (a ⊗  b ⊗  c), eventualmente zero. Occorrerebbe quindi

      R ∈ J+a ⊗ (F₂¹⁶ ⊗ F₂¹⁶),

dove nel primo modo (a) può essere qualsiasi vettore nonzero e i due fattori restanti sono **rilassati a una matrice arbitraria**. Il caso del contributo zero è impossibile poiché (R ∉ J), incluso nel controllo di destra nonzero.

Il preparatore crea 320 funzionali duali deterministici, ne verifica l'annullamento su tutte le colonne di J, e ne verifica la valutazione sul carry. Per ciascuna delle 65.535 direzioni A, il solver tratta le 256 colonne della fetta **senza vincolo di rango**, aggiornandole in ordine Gray e controllando membership del carry compresso. Nessun caso compatibile in ciascuna delle cinque classi, in alcuno dei tre modi (983.025 direzioni totali); la compressione può lasciare casi spuri, non escludere casi esistenti. Il solver indipendente `exhaust_rows.cpp` traspone i dati e risolve il sistema lineare per righe, cercando direttamente una contraddizione. Verifica C3/C4/C5 modo 0 concorde; le contraddizioni emergono entro il prefisso rispettivamente di 224, 225 e 226 righe. File `class-seeds/arbitrary-single/*_mode*_7412027.*`.

L'ostacolo si trasferisce per riordini e isotopie standard dei tre spazi sottostanti di dimensione quattro: ogni cambio di base in (GL_4(F₂)) è prodotto di permutazioni e shear elementari, ognuno dei quali ha un lift unimodulare. Non occorre affermare che le cinque classi note esauriscano le decomposizioni binarie rank47.

## Conseguenza già certificata nei tre modi: nessuna scissione rank-one integralizzabile

Anche uno schema rank48 che riduca a **48 termini nonnulli** può essere escluso se proviene da una scissione rank-one. Per esempio si rimpiazza (a ⊗  b ⊗  c) con (a ⊗  b ⊗  d) e (a ⊗  b ⊗ (c+d)) in F₂. Come baseline integrale per l'ultimo fattore della seconda parte si usa (c-d), preservando esattamente la somma del termine prima della scissione. Lo span jacobiano della decomposizione scissa è allora contenuto in

     J + (F₂¹⁶ ⊗ F₂¹⁶) ⊗  d.

Infatti le derivate nelle due direzioni A e B usano i terzi fattori (d,c+d); le direzioni con (c) sono già in J, e tutte le derivate C usano la coppia originale (a,b). Se il carry resta fuori dalla somma di J con qualunque fetta arbitraria nel modo C, la scissione non può ammettere un lift mod4. Lo stesso vale negli altri modi. Viceversa una coppia distinta di termini nonnulli che condivide due fattori su F₂ è proprio una tale scissione del termine ottenuto fondendola. Non si presume che ogni schema rank48 binario abbia una coppia fondibile.

## Riproduzione

```sh
clang++ -O3 -std=c++20 class-seeds/arbitrary-single/exhaust.cpp -o class-seeds/arbitrary-single/exhaust.run
clang++ -O3 -std=c++20 class-seeds/arbitrary-single/exhaust_rows.cpp -o class-seeds/arbitrary-single/exhaust_rows.run
for n in AT47 KM47 C3 C4 C5; do
  for m in 0 1 2; do
    python3 -B class-seeds/arbitrary-single/prepare.py "$n" "$m"
    p="class-seeds/arbitrary-single/${n}_mode${m}_7412027"
    class-seeds/arbitrary-single/exhaust.run "$p.bin"
  done
done
```
