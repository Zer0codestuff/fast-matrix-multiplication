# FMM-F06. Terza classe: rank50 ancorato su Z[1/3], ma non integralizzabile per isotopia

Il seed C3 è il rappresentante della [tabella di Tomar](https://hexagonmath.org/2611.00375v2) con firma 272. Undici shear unimodulari da indici condivisi abbassano il supporto binario da 873 a 488 e il peso del carry da 1.143 a 428. Nel nuovo sistema si trovano le tre correzioni mod4 `((3,4097,3),(32768,6065,160),(32979,4097,2))`. Invertendo esattamente le basi, le correzioni nel rappresentante originale diventano `((1365,48048,3855),(57358,64224,2184),(38188,48048,1542))`. Tutte e tre usano direzioni A native diverse; la coppia con B=48048 condivide una direzione che **non** è taggata nell'originale. Ciò concorda col risultato F05: costo esattamente tre mod4 nella famiglia nativi/peso≤2, ma nessuna coppia può condividere un tag nell'originale.

## Lift esatto con denominatore dispari

Lo scheletro rank50 nella nuova base ha 90 parametri dopo gauge; 79 vincoli lineari lasciano 11 parametri, senza condizioni quadratiche residue. Tutte le 2.048 classi nella sezione normalizzata salgono mod8; nessuna delle due sezioni testate ammette un rappresentante mod8 con coefficienti interi in [−3,3]. La ricerca con attivazioni di zeri e alfabeto esteso [−4,4] su 48 punti (144 casi di attivazione, 3.168 scelte di segni, pesi minimi osservati 4) non ha trovato una soluzione mod16; questa **non è esaustiva**.

Il punto 0 sale fino a `2^16`, con cifre periodiche negli ultimi passi. Da questo **non** si inferisce esattezza, ma si ricostruiscono candidati: bilanciando 3 volte le coordinate mod64 emerge uno schema razionale che verificando dà esattamente il tensore, con solo tre pesi primitivi frazionari, di denominatore 3, nei termini 0,13,28. Ripristinate le basi, le 47 componenti native riducono esattamente al seed C3 ordine per ordine. File `class-seeds/C3/anchored_rank50_Z_localized_factors.json` e `class-seeds/C3/anchored_rank50_Z_localized_FMMQ1.txt.gz`, SHA-256 ASCII `33279dfdbea4c84b5f468b8906519c8cded0d1fa0123c6885c3de13d5c61d370`. Il verificatore C++ del progetto conta 4.096 equazioni, 0 violazioni, 1.476 nonzero, denominatore globale 3 e tre prove non commutative. Lo schema è valido su ogni anello con 3 invertibile al centro, incluso ogni `Z/2^n Z`; non è uno schema su Z.

## Ostacolo assoluto all'integralizzazione di questi stessi termini per isotopia comune

Scrivendo il termine primitivo i come λ_i(a_i⊗b_i⊗c_i), il numero
```
lambda_0 lambda_8 tr(a_0 b_8 c_0) tr(a_8 b_0 c_8)
```
è una contrazione intera dei due tensori rank1 (si scambia solo l'indice collegato al fattore B). È preservato da ogni tripla di cambi di base condivisi invertibili, poiché ciascun prodotto al centro della traccia è coniugato. Se i tensori fossero entrambi interi, il numero sarebbe intero: è una somma di prodotti di loro coefficienti. Il certificato `class-seeds/C3/isotopy_integrality_obstruction.json` dà invece residuo numeratore 2 modulo denominatore 3. Dunque nessuna isotopia comune, anche razionale o 3-adica, può integralizzare **questa specifica decomposizione termine per termine**. Non si vieta cambiare i termini con una decomposizione esatta diversa. Come controllo più debole separato, l'enumerazione di tutte le 9.528.128 triple di lattice vicini in grado 1 su F3 non contiene alcuna integralizzazione e lascia almeno tre termini non interi; la contrazione basta a scartare anche lattice lontani.

## Riproduzione

```sh
sh class-seeds/run_tomar.sh C3-sparse
FMM_SEED_DIR="$PWD/class-seeds/C3-sparse" python3 -B km47/quick_climb.py 1 1 16
python3 -B class-seeds/rational_reconstruction.py C3 class-seeds/C3-sparse/km50_candidate001_point0_mod65536_factors.json
./audit_user_fmm_verifier.run class-seeds/C3/anchored_rank50_Z_localized_FMMQ1.txt.gz
python3 -B class-seeds/lattice_invariant_obstruction.py class-seeds/C3/anchored_rank50_Z_localized_FMMQ1.txt.gz
```
