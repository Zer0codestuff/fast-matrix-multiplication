# C-FMM-127/128/129/130 · Sei cubi polari esclusi a ogni ordine

Nella classe rank22 razionale ciclica esterna con 4 orbite noncubiche e 10 cubi, dopo normalizzazione tetraedrale razionale C124, la configurazione con esattamente **sei cubi polari e nessun'orbita noncubica polare** è impossibile a ogni ordine. Insieme a C123–126, se i poli sono esattamente sei, l'unica configurazione rimanente è un'orbita e tre cubi con almeno un ordine ≥2.

## Riduzione ad algebre finite

C130 dimostra che il funzionale cubico sui sei punti 2-locali è integrale sul loro anello di coordinate R. La riduzione A=R/2R può quindi essere rimpiazzata con il quoziente per Ann(λ)={a:λ(aA)=0}: la forma trilineare e la centrale non cambiano. Il quoziente è commutativo Gorenstein (il pairing λ(xy) è nondegenere), di dimensione 5 o 6 perché la centrale polare ha rango≥5. C130 scarta i tre cluster da due punti, perciò ci sono al massimo due fattori locali residui su F2. L'immagine E delle coordinate include l'unità, genera il quoziente e ha dimensione≥5.

Per completezza, le locali Gorenstein binarie di dimensione≤6 sono coperte dai seguenti modelli, senza bisogno di supporre raggiungibilità 2-adica:
- Dimensione 1 o embedding dimension 1: algebra banale o catena curvilineare. Quadrato massimale zero con embedding dimension≥2 non è Gorenstein.
- Se il quadrato è unidimensionale (socle), il prodotto sull'ideale massimale modulo il quadrato è una forma bilineare simmetrica nondegenere. Over F2 è rappresentata da identità o da somma di piani iperbolici alternanti, se la dimensione è pari. Più in generale nel caso allungato con dimensione 1 in ogni grado≥2, si sceglie t con t² nonzero al grado2 e t^j generatori di ciascun grado; il confronto associativo p(x,y)α(z)=p(y,z)α(x) mostra che gli altri generatori y hanno ty∈m³. Togliendo a y combinazioni delle potenze t²,... si rende ty=0. I prodotti dei y stanno allora nel socle; la loro forma deve essere nondegenere e le due classi sopra bastano.
- L'unica funzione di Hilbert rimanente, per dimensione≤6, è (1,2,2,1): se m³=0 e m² ha dimensione≥2, il socle è troppo grande; se h₂=1 e h₃>0, la relazione associativa precedente forza h₃=1 e ogni grado successivo è generato da potenze di t. Per (1,2,2,1), scelta una base x,y a grado1, c'è un solo kernel lineare tra x²,xy,y² a grado2. Si provano le 7 possibili relazioni residue, le due correzioni di socle della relazione (sulle due monomiali base si prende il sollevamento esatto), e ogni pairing invertibile 2×2 tra gradi1 e2; infine si verifica l'associatività. Così ogni algebra possibile è rappresentata almeno una volta.

La routine C127 produce 43 modelli di algebra/prodotto e prova tutti gli E, i funzionali Frobenius λ e gli ell=f(I) compatibili con diag(B)=B(ell,·) e rango B≥5. Deduplica esattamente per (E,F,B,T,ell) in coordinate: **7.304 modelli**, tutti d=dim E=5 e rango centrale5. Il tensore polare, per ogni embedding, è dunque supportato in S di dimensione5, che coincide con l'immagine della sua slice centrale.

## Atomi booleani e isometria

Nel pairing B0=tr(YZ), rango residuo≤4 implica necessariamente che la correzione di rango5 sia un proiettore onto S (identità sulla propria immagine), perciò S è nondegenere e i quattro cubi regolari, tutti a traccia1, sono in S^⊥. Come sono quattro per il rango4, i loro fattori e_i sono ortonormali. Per ognuno, il residuo V ottenuto sottraendo le quattro orbite wedge soddisfa esattamente

    V(e_i^#,·,·)=e_i⊗e_i.

Inoltre ciascun e_i deve annullare il supporto congiunto della mappa F=Q(V)+B0, giacché i quattro cubi trace-active contribuiscono F=0. Una scansione esatta C128 dei 28^4 profili, con tutte le 16 orientazioni, prova tale identità per ogni e a traccia1 nell'annullatore. Passano 446 profili diagonali compatibili con le firme C127, 7.136 orientazioni; solo 8 orientazioni hanno quattro atomi (nessuna ne ha cinque nel campione filtrato).

Gli atomi di ciascuna orientazione determinano univocamente il residuo polare T=V+Σe_i³. Resta esattamente una questione di isometria nella dimensione5: si prende una base ortonormale di S col pairing tr, e si confrontano le coordinate di T con quelle dei modelli C127 in loro basi ortonormali per B. Il gruppo ortogonale binario dimensione5 ha 720 elementi, qui non usato come assunzione: il codice enumera ricorsivamente tutti i frame ortonormali e verifica che risultino 720. Ogni target è riportato su tutti i frame e i modelli su un singolo frame ciascuno, sufficiente per testare ogni possibile isometria. Si ottengono 120 forme normalizzate target tra gli 8 orientamenti, 7.304 confronti modellistici, **nessuna corrispondenza**.

Riproduzione esatta:
- fmm_binary_cyclic_six_gorenstein.py → C-FMM-127-F2-six-gorenstein-models.json
- fmm_binary_cyclic_five_ideal_binary.py → C-FMM-128-F2-six-cube-Gorenstein-Boolean-ideals.json
- fmm_binary_cyclic_five_ideal_match.py → C-FMM-129-F2-six-cube-Gorenstein-isometry.json
- C-FMM-130-six-polar-cubes-integrability.md per il passaggio a λ intero e la discesa del pivot.

Il controllo C128 più generale senza firme, opzionale, non va scambiato per una prova contro tutti i poli: l'argomento degli atomi richiede supporto della cubica polare uguale al suo centro, qui dato da tutte le forme C127 (quanto alla parte nonintegrale, la contraddizione separata è centrale).
