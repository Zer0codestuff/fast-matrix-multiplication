# FMM-F04. Replicazione su Kauers–Moosbauer: costo di tre correzioni in una famiglia

Seed indipendente rank47 dall'[articolo primario di Kauers–Moosbauer](https://arxiv.org/abs/2212.01175), espressione ufficiale [`444-47-mod2.exp`](https://github.com/jakobmoosbauer/flips/blob/main/solutions/444-47-mod2.exp). Il file locale `km47/444-47-mod2.exp` ha SHA-256 `3f7d141d494a93fd4a674bae2a31e96e413a8eaa05a224d986afd98641e8051e`. La convenzione ciclica in traccia è già corretta senza trasporre C. I 47 termini sono in ordine sorgente e verificano tutte le 4.096 equazioni mod2.

## Certificato mod4 e limite inferiore circoscritto

- Il costo in famiglia è **esattamente 3 persino su Z** anche per questo seed binario. Il vincolo di famiglia (come in F01) è che ogni tensore di correzione rank1 abbia almeno una direzione nativa o di peso di Hamming ≤2 nel proprio asse. Gli assi delle due correzioni ipotetiche sono scelti indipendentemente. Nessuna deduzione su tutte le direzioni, su riduzioni con termini extra che si cancellano ma sono individualmente nonzero mod2, o sul rango non ancorato del tensore.
- Le liste taggate sono 169, 178, 170, per 517 in totale. I 133.903 confronti fra coppie con ripetizione lasciano 29 coppie dopo il test con due slice senza rango, usando 512 forme lineari nel duale Jacobiano. Tutte le 29 sopravvivono anche nel quoziente pieno nel rilassamento a due slice. Le distribuzioni dei casi e dei superstiti per coppia di assi `00 01 02 11 12 22` sono rispettivamente `14365 30082 28730 15931 30260 14535` e `0 7 0 11 9 2`. Dopo aver imposto rango uno, i due solver indipendenti (riduzione column-oriented o per righe trasposte) coincidono esattamente sul set dei 1.062 candidati compressi. Il confronto dei sindromi nel quoziente Jacobiano non trova nessuna coppia di rank1 compatibili. La compressione non ha falsi scarti; ogni soluzione del sistema più forte è candidata del sistema proiettato.
- I tre tensori di correzione mod4 di un certificato positivo hanno maschere `((2,32,273),(32,32,17478),(208,12315,18020))`. I primi due hanno la direzione 32 nell'asse B; l'ultimo ha 208 (direzione nativa in asse A). Il file `km47/km50_candidate001_mod4.json` contiene tutti i termini, oltre al carry tangente e a queste maschere. Due termini con lo stesso B sono comunque ciascuno rank1; non si restringe implicitamente la nozione di correzione agli assi distinti.
- Non è nuovo il non-lift con un solo addendo: il [preprint pubblico](https://proofxiv.org/papers/e30bb664-4af4-4072-98ca-7b84c02e631a) già lo esclude. Il punto qui è separare due e tre correzioni nella famiglia, con un test positivo esplicito, non il confronto con Strassen² rank49.

## Lift su Z con esatta specializzazione binaria

Il file `km47/km50_integer_factors.json` e l'export `km47/km50_integer_FMMQ1.txt.gz` (SHA-256 del testo non compresso `6e6049b3a6fdf2fed20f4c224b9904d89a134659a347b8d84ac886deea2cebce`) sono una decomposizione di 50 prodotti interi. I primi 47 termini riducono esattamente, **in ordine**, alla sorgente KM; gli ultimi tre sono prodotti nonzero su Z di cui un fattore è pari. Il programma indipendente `km47/verify_km_f04.py` non dipende da NumPy e ricontrolla tutte le 4.096 equazioni; il verificatore C++ del progetto ricontrolla l'export con 1.029 nonzero, denominatore 1, zero violazioni e tre prove su blocchi non commutativi. I coefficienti della forma ancorata sono in [−7,8].

Per superare il fallimento del bilanciamento diretto, `km47/sparse_gauge.py --shear` applica nove shear unimodulari a indici condivisi, ciascuno agendo con trasformazioni reciproche `A_k := A_k P, A_(k+1) := P^−1 A_(k+1)`. In questa base il supporto binario dei primi 47 passa da 677 a 503. Si ricalcola il portatore mod4 privilegiando le colonne del Jacobiano delle coordinate dispari prima delle pari. Questa scelta usa 55 variazioni su coordinate pari invece delle 606 pari native nonzero nella rappresentazione di partenza. Nella sezione trasformata, esattamente 6.144 degli 8.192 punti passano mod8 senza limite di alfabeto e nessuno passa mod8 con soli coefficienti [−2,2]. Con alfabeto [−3,3] il punto 1 dà invece una soluzione **esatta su Z**, con soli 626 coefficienti nonzero e coefficienti effettivi [−2,3]. L'inversione esatta degli shear preserva l'identità di traccia e riporta il seed originale. Il calcolo non presuppone che un'alta precisione sufficiente implichi esattezza.

## Precisione successiva del portatore originale

Il completamento specifico ha 95 parametri nella sezione di gauge del kernel; 82 vincoli lineari lasciano una famiglia di 13 parametri e una condizione quadratica residua. Il punto 0 e i successivi 1–3 hanno lift sia mod8 sia mod16 con tutte le 4.096 equazioni; i quattro file `km47/km50_candidate001_point{0,1,2,3}_mod16_factors.json` ne sono i certificati. La scelta bilanciata ovvia dei quattro non è esatta su Z: il lift a precisione finita non va scambiato per un algoritmo intero.

## Replay

Dalla radice del ramo, `sh km47/replay.sh`, che rifà parsing, quozienti e ricerca; i tre binari C++ sono gli stessi di F01. `python3 -B km47/quick_climb.py 1 4` rigenera i quattro certificati di precisione. Per il punto 0 la salita con lookback è stata verificata anche fino a `2^20`; `python3 -B km47/quick_climb.py 1 1 20`. I file sono tutti locali.

Per riprodurre il certificato su Z (non serve il replay dei quozienti):

```sh
python3 -B km47/sparse_gauge.py --shear
KM_ALPHABET=3 python3 -B - <<'PY'
import sys
sys.path.insert(0,'km47')
from complete_km import read,lift,full_tensors
F=read('km50_candidate002_mod4.json')['terms']
assert lift(F,full_tensors(F)[1],2) is not None
PY
python3 -B km47/verify_km_f04.py
./audit_user_fmm_verifier.run km47/km50_integer_FMMQ1.txt.gz
```

