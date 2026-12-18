# FMM-F05. Barriera per due correzioni sui cinque rappresentanti binari noti

I cinque rappresentanti AT47, KM47, C3, C4 e C5 sono quelli della [tabella primaria di Tejasvi Singh Tomar](https://hexagonmath.org/2611.00375v2). Per C3–C5 sono stati importati esclusivamente i 47 tripli di maschere dell'appendice e ricontrollate tutte le 4.096 equazioni mod2, non eseguito codice esterno. Le firme di somma dei ranghi delle matrici dei fattori sono 272, 282 e 274 rispettivamente; insieme a 278 (AT) e 276 (KM) distinguono le cinque classi secondo la stessa fonte.

## Risultato finito

Fissiamo ciascun rappresentante e ancoriamo i suoi 47 termini mod2. Le correzioni aggiunte sono separatamente invisibili mod2 e, dopo divisione per 2, ciascuna nonzero deve avere almeno una direzione nativa o di peso di Hamming ≤2 nel proprio asse. È una proprietà dei rappresentanti pubblicati con queste liste: la parte coordinate/peso≤2 non è invariante rispetto a tutte le isotopie.

| Seed | Direzioni nei tre assi | Coppie taggate | Due slice arbitrarie compatibili | Candidati con una correzione rank1 e l'altra slice |
|---|---:|---:|---:|---:|
| AT47 | 167, 167, 165 | 124.750 | 30 | 1.152 compressi; nessun abbinamento con due rank1 |
| KM47 | 169, 178, 170 | 133.903 | 29 | 1.062 compressi; nessun abbinamento con due rank1 |
| C3 | 181, 179, 178 | 144.991 | 5 | 0 anche compressi |
| C4 | 179, 182, 181 | 147.153 | 0 | 0 già con due slice senza rango |
| C5 | 167, 173, 173 | 131.841 | 12 | 0 anche compressi |

Le prime due righe sono F01 e F04; per C3, C4, C5 c'è un limite strettamente più forte: **nessuna** soluzione mod4 con un rank1 e una slice arbitraria, con entrambe le direzioni taggate. I due enumeratori indipendenti in C++ concordano sull'insieme vuoto; tutte le coppie residue del primo filtro risultano effettivamente compatibili nel quoziente pieno senza la restrizione di rango. La scansione completa è un'esclusione, non un timeout: 65.535 scelte nonzero della prima direzione libera e soluzione lineare completa nella seconda, in ciascuno dei due orientamenti. Le due compressioni lineari consentono falsi candidati, mai falsi scarti.

**Conseguenza sui tripli.** In C3, C4, C5, un eventuale completamento con tre correzioni rank1 di questa famiglia non può avere due correzioni con una stessa direzione taggata nello stesso asse. Se ci fosse, la loro somma starebbe in una slice arbitraria in quella direzione, e il terzo prodotto sarebbe il rank1 residuo. In C4 sono escluse perfino due slice arbitrarie taggate: non si può rappresentare il carry nel quoziente Jacobiano con un qualsiasi numero di correzioni tutte situate nelle stesse due slice taggate. In AT e KM la costruzione positiva a tre usa precisamente una coppia che condivide una direzione taggata; questa differenza impedisce di trasferire direttamente tale costruzione, non dimostra l'impossibilità di tre correzioni nelle altre classi.

Non si esclude due correzioni con direzioni interamente arbitrarie, non si dimostra un limite inferiore per un algoritmo non ancorato e non si sostiene che a tutte e cinque le classi bastino tre prodotti.

## Replay

Adapter misurabile: `python3 -B class-seeds/prepare_tomar_classes.py C3 C4 C5`; replay completo (stessi tre binari indipendenti di F01) `sh class-seeds/run_tomar.sh C3 C4 C5`. Tutti i risultati e i metadati deterministici sono nei sottorami `class-seeds/C3`, `C4`, `C5`; riepilogo numerico `class-seeds/five_class_obstructions_C3_C4_C5.json`.
