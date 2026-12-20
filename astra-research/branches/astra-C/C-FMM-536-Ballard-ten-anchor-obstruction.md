# C536 · Ostruzione di anchor a due lati: decuple Ballard 206 e 254 chiusi

**Risultato:** rango ordinario esatto 10 in caratteristica zero per i casi 206 e 254 delle 306 classi residue della formula Ballard S2fix fissata (input C414). Con C530/531 il registro arriva a **290/306**, 16 aperte. Non è un lower bound per tutte le formule MM3.

## Lemma usato

Sia T conciso nella prima modalità di dimensione d e ipotizza una formula con r termini. Scegli d fattori di prima modalità indipendenti. La base duale contiene d slice ancora indipendenti, ciascuna con al massimo `k=r−d+1` termini attivi. Per un anchor x con matrice X di rango **esattamente k**, i k fattori di ciascun lato attivi sono indipendenti: generano esattamente i supporti riga e colonna di X. Perciò tutti i termini attivi spariscono nella doppia osservazione

`Y ↦ (Y|ker X, (ker X^T)^T Y)`,

che equivale a dimenticare il blocco dentro `im X × im X^T`. Rimangono al più `d−1` generatori, ognuno rank-one (o zero) separatamente nelle due osservazioni. Se l'immagine Z dell'intero spazio di slice ha dim `d−1`, questi generatori sono una base di Z. I loro quadrati di Veronese sono indipendenti e appartengono tutti al kernel della mappa lineare dei minori 2×2 dei due rettangoli, su `Sym² Z`. Segue il limite esatto

`rank(quadrics) ≤ binom(d,2)−(d−1)`.

È sufficiente un iperpiano ℓ=0 con nessun anchor ammissibile fuori. Si normalizza ℓ(x)=1, si usa `rank X≤k` (caso più debole), e si elimina la varietà risultante. Non si presume genericità e non si esclude automaticamente se `rank X<k` o il rango residuo non è pieno.

## Due replay esatti indipendenti

- **206:** proiezione 7×6×7, k=3, normalizza a₂−a₁=1. Da tutti i minori 4×4 rimangono esattamente i due punti con `a₀=a₃=a₄=a₅=a₆=0`, `a₂∈{0,1}`, `a₁=a₂−1`. A entrambi, rango X=3, dim Z=6, e un minore 16×16 della mappa delle quadratiche è nonzero, contro il limite 15. Il prodotto dei tre determinanti che verificano queste condizioni è 1 per entrambi.
- **254:** proiezione 8×6×7, k=2, normalizza a₀+a₃+a₆=1. I minori 3×3 danno la retta `a₁=a₂=a₇=0`, `a₃=a₄=a₅=1−a₆`, `a₀=0`. Il limite delle quadratiche è 21. Due witness di ordine 22, combinati con i pivot di rango X=2 e dim Z=7, danno `(a₆−1)^45` e `a₆^45`; coprimi, dunque **zero eccezioni**, anche sui complessi.

`fmm_Ballard_ten_anchor_exact_audit.py` rilegge direttamente le coordinate originarie, ricostruisce tutti i minori della slice (non usa i coefficienti Cauchy–Binet del primo scout), e rigioca le tre serie di minori del witness ricostruendo i kernel con inversioni esatte. Input C534 e output C536 JSON con polinomi fattorizzati. C533–C534 su 203 e 294 lasciano alcuni anchor reali di rango inferiore o con residuo non conciso; non sono certificati di 10.
