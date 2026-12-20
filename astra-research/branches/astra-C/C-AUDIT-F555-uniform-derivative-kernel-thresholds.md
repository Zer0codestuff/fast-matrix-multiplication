# Revisione mirata F555: dim N≤p−20, pivot e soglie Cartan/H25 uniformi

Incarico limitato al delta nuovo §§1–2 e al terminale H25, non una nuova revisione di tutti i gruppi o dei poli. Ho ricostruito la selezione delle κ in F500 e riletto gli usi originali di F339 in F340/F425/F428–F430/F432/F493. **Non ho trovato circolarità o uso residuo di N=0 in questi passi.**

## Derivata simultanea e indipendenza delle coordinate

Lavora sopra \(K=k(a_0)(t)\) se il riferimento è scelto con coordinate indeterminate, con \(d/dt\) che fissa \(a_0\); oppure fissa prima un riferimento costante sufficientemente generico. Tutte le linearità qui sono su K. Con la stessa convenzione F500, \(n\in N\subset J\) dà
\[
  \kappa_i=n_i/\lambda_i(t)(a_0)^2 .
\]
Quindi \(N\to C\) è un isomorfismo lineare sulle pesature, senza affidarsi a scelte di basi compatibili per i diversi n. Soprattutto, **il riscalamento \(\kappa\mapsto \kappa\lambda(a_0)^2\) ha immagine esattamente N, già dentro \(J\subset P\)**. Si può dunque evitare anche di introdurre un secondo pivot generico: le c−1 coordinate scelte indipendenti su C lo sono su N dopo riscalamento invertibile e quindi su P. Non serve che nessuna singola κ abbia supporto pieno.

Scegli \(\kappa\ne0\) nella retta (o più in generale nel kernel nonzero) delle c−1 equazioni indipendenti, per algebra lineare nel campo K. Le coordinate scelte sono funzioni razionali identicamente zero, non zeri a un t speciale. L'identità \(W\,\mathrm{diag}(\kappa)S=0\) vale identicamente e si differenzia nelle valutazioni fisiche originali. Dipendenza razionale della κ scelta sia da t sia dal pivot fissato non è un problema: \(\kappa'\) è esattamente il termine lasciato sul lato sinistro e non fa riapparire le coordinate identicamente nulle. L'altro lato è l'iniezione simmetrizzata \(D\otimes\nu(D)\) di rango 6·7/2=21 per caratteristica zero. La sua iniettività usa solo \(\nu\) per il vettore nonzero scelto, disponibile geometricamente dalla normalizzazione forte; non richiede indipendenza delle ν per diversi n.

Il codice pesato, di rank≥21, sta in \(P\cap\ker\{\ell_i:i\in I\}\), che ha dimensione esattamente \(p-(c-1)\) per l'indipendenza provata. Dunque \(c\le p-20\) se c>0. Il risultato è necessario già al generico per t e pivot a₀ nel loro campo, e può essere specializzato su un aperto denso dove i ranghi/funzioni sono definiti. N non viene variato per dimostrare la crescita fisica: quella crescita si sceglie separatamente al pivot generico, e gli aperti si possono intersecare. Non noto un problema di quantificatori.

## Soglie effettive prima dell'eliminazione

Dalle pure disuguaglianze si ha l≤13 (per m≥8), dunque \(c\le m-7\) o zero; si vieta **c≥m−6** senza dover sapere che c sia zero. La crescita su dimensioni ≥m−4 è precedente ai passi sotto e non usa c.

- **F340 l7/l10, ρ6:** l'onto della prima componente annulla integralmente il primo kernel fisico di dim m−6. Nel l10, l'iperpiano contiene lo stesso K (minore aumentato) e il suo primo rango è5, quindi la preimmagine finale della riga nulla ha ancora esattamente dim m−6.
- **F425 l8/9, ρ5, e₂=1:** l'onto ristretto uccide K di dim m−5. L'altra alternativa ha prodotto fisico minimo dell'iperpiano e viene esclusa da crescita/variazione del pivot senza usare N=0. L'uso originale dell'unicità della fibra è già sufficiente; la crescita di F555 aiuta direttamente.
- **F428/F429, discesi:** il medesimo K fisico di dim m−5 resta contenuto in ogni restrizione per il minore di massimo rango. Se la prima proiezione diventa onto, si uccide tutto K. Nella discesa +1, se F(K) è una retta e le righe scalari hanno rango ≤1, il loro kernel comune ha dim≥m−6. Se rango≥2, le equazioni skew spengono quella retta in ogni componente; il passaggio al quoziente V/K e la preimmagine finale di dimensione m−4 necessitano soltanto della crescita che dà ≥2 contro immagine ≤1. Anche alla fine della discesa r=1 si uccide il K originale e non soltanto una singola direzione.
- **F430 l7 e₂2:** I=0 uccide K di dim m−5; riga scalar comune ⇒ kernel≥m−6; caso di ≥2 righe dà I⁵ e il quoziente finale come sopra, non usa assenza assoluta (né una proibizione di singola direzione in un esteso).
- **F432:** il ramo ρ5,H≤25 riusa esattamente la discesa +1; per ρ6,H≤24 l'onto annulla il primo kernel intero, dim m−6. Non si introduce l=6 come premessa prima di aver escluso gli altri profili.

La soglia è numericamente stretta anche a l=13; \(m+l-20\le m-7<m-6\). A m8 si usa la crescita separata F432, già auditata, ma le dimensioni-kernel coincidono le stesse formule.

## Terminale H25 con m grande dopo h=m

Dopo l=6, il nuovo limite è \(c\le\max(0,m-14)\); il ramo con primo rango6 ha dim K₁=m−6 e l'argomento lineare dell'annullatore dà dim I≤1. Se I=0 la soglia è m−6, se I è retta con al più una riga scalare la soglia è m−7; entrambe maggiori del cap già per m=8 e poi uniformemente. Se vi sono due righe, la skew contiene tutto I⁵: ogni tuple nell'annullatore uccide I. Il passo “momenti effettivi separano il quoziente” è **precisamente** h=m (F493), non discende dal nuovo bound e non viene usato prima di h=m. Nessuna assunzione N=0 è necessaria qui.

**Esito:** approvo il delta richiesto (lemma quantitativo, tutte le soglie Cartan elencate, H25). Il testo deve mantenere la differenza tra la prova su campo caratteristica zero di questo delta e Q per il prerequisito Gale. La verifica uniforme dei passi h1/virtual node e H26/poli non rientra in questa nota. Nulla pubblicato.
