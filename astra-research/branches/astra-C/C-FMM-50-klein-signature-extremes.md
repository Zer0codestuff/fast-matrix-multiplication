# C-FMM-50 · Tre firme escluse per MM3 con il Klein di Laderman

Stesso modello denso C49, su caratteristica zero: ai vertici A,B,C le parti di dimensione 2 hanno carattere Klein 0 e le rette hanno i tre caratteri non nulli distinti α,β,γ. In una decomposizione di lunghezza 22 chiusa in orbite, sia u il numero di orbite libere di taglia 4. Le possibilità **u=1 e u=5** sono impossibili; con u=4, C49 esclude la firma (4 libere, 3 di taglia 2, nessuna fissa). Restano u=2,3 e altre firme u=4; nessuna conclusione per tutta la simmetria Klein o per rango22 generale.

## Il cubo degli otto pattern veri

Ogni vertice sceglie piano 0 o retta dispari. Si ottiene un cubo di 8 pattern di grado diversi e non nulli. I loro ranghi, in funzione del peso (numero di vertici sulle rette), sono

```
peso 0: 7      peso 1: 4      peso 2: 2      peso 3: 1.
```

Infatti i sottotensori sono MM_(2,2,2), prodotto esterno, prodotto scalare in due componenti e un prodotto semplice. Gli altri otto pattern con somma grado zero sono nulli.

Un'orbita libera può contribuire in ogni pattern. Un'orbita di taglia 1 può contribuire in un singolo pattern. Un'orbita di taglia 2 ha stabilizzatore un sottogruppo di ordine 2; i coset consentiti dei tre fattori fissano due dei tre stati vertice, e lasciano libero il vertice il cui carattere dispari è annullato dallo stabilizzatore. Quindi una taglia 2 è supportata su al più **un bordo del cubo** dei pattern veri e su altri due pattern nulli. Si usa il supporto consentito, anche se qualche coefficiente potrebbe essere zero. Per vedere il bordo, valuta i tre gradi sul generatore dello stabilizzatore: così due vertici dispari valgono 1 e il terzo 0; la terna delle differenze fissa univocamente i due stati che valgono 1. Gli altri due pattern sono quelli in cui il grado del fattore che non tocca il vertice libero prende l'altro carattere nel suo coset.

Segue il limite di volume `4u + Σ_(stati s) max(0,r(s)−u)`. Per u=0,1,2,3,4,5,6 è rispettivamente 26,22,19,19,19,22,25. Quindi per una formula a 22 gli estremi sono u=1,5, ed entrambi devono saturare tutti i vincoli deficit.

## u=5

Restano due termini utili soltanto per (0,0,0), quindi devono essere due orbite fisse in quel grado; un unico bordo non può contribuire due volte nello stesso pattern. Il blocco (0,0,0) ha 7 termini e quindi è un'equivalenza di Strassen. In ogni grado nonzero contribuiscono le stesse cinque orbite libere. L'insieme dei cinque Strassen è eccezionale (rango <4 su colonne) al più in uno dei tre fattori, per la tabella C49. Scegli il grado il cui fattore scalare è quello eccezionale (o qualunque se nessuno): entrambi i lati vettoriali hanno rango4. Il contrasto a cinque semi di C49 esclude la firma.

## u=1

L'orbita libera deve dare un contributo non nullo a tutti gli otto pattern veri: ogni capacità è satura e c'è un solo termine libero disponibile in ciascun pattern. In particolare i tre blocchi peso 1 rendono non nulli i sei vettori dei gradi nonzero sui lati vettoriali; il peso 3 rende non nulle le tre componenti scalari degli altri gradi nonzero; il peso 0 rende non nulli tutti i vettori grado0. Dunque la libera contribuisce non zero anche a **ogni** pattern nullo.

Tutti i posti dei pattern veri sono saturati: gli altri bordi/punti non possono toccare il peso 3 e i punti non sono disponibili sui pattern nulli. In un pattern nullo non può esserci **un solo** bordo che corregge la libera: l'annullamento tra due tensori decomponibili non nulli imporrebbe la proporzionalità delle rispettive forme in ciascun fattore, e questo viola uno dei ranghi saturi nei due endpoint del bordo.

- Bordo fra peso 0 e peso 1: ogni pattern nullo associato condivide con l'endpoint 0 il grado di uno dei due lati che toccano il vertice libero. Nel pattern 0 i due termini (libera e bordo) sarebbero proporzionali su quel lato, impossibile per la rigidità di Strassen.
- Bordo fra peso 1 e peso 2: scriviamo ad esempio stati (A=0,B=1,C=0) e (A=1,B=1,C=0). I gradi degli endpoint sono (β,β,0) e (γ,β,α), e quelli nulli associati sono (β,γ,α) e (γ,γ,0). Nel primo caso la proporzionalità è sul fattore Z vettoriale dell'endpoint peso 2, che non può allineare i suoi due termini minimi di un prodotto scalare di dimensione 2. Nel secondo è sul fattore Z di uscita dello stesso prodotto esterno nell'endpoint peso 1, i cui quattro vettori d'uscita devono essere indipendenti. La rotazione dei tre ruoli e la trasposizione danno tutti gli altri casi.

Di conseguenza ciascun pattern nullo richiede almeno **due** bordi. Ora i due pattern nulli con tre gradi nonzero `(β,γ,α)` e `(α,β,γ)` sono coperti soltanto da bordi fra peso 1 e peso 2. I rispettivi insiemi di bordi sono disgiunti: ogni tale bordo ha un pattern nullo con tutti i gradi nonzero e uno con un grado zero (come nell'esempio). Servirebbero almeno quattro bordi distinti, ma i tre endpoint di peso 2 hanno ciascuno un solo posto disponibile dopo la libera. Contraddizione.

**Limiti:** questa estensione usa soltanto capacità dei pattern, rigidità di Strassen e cancellazione di due termini semplici; non dice che i casi centrali u=2,3 siano numericamente facili né che qualunque rank22 debba rispettare l'azione V4.
