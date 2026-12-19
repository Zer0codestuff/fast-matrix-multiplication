# C-FMM-114 · Nel settore ciclico con quattro orbite, ogni eventuale rank22 razionale richiede almeno cinque poli

**Conclusione esatta, ma di portata delimitata.** Una formula razionale per il prodotto 3×3 con 22 termini, stabile sotto il ciclo esterno, con quattro orbite di taglia3 e dieci cubi fissi, deve avere **almeno cinque tensori semplici 2-adicamente polari**. Il polo è quello di almeno un coefficiente del tensore semplice, quindi non cambia riscalando i suoi fattori. Il caso con ≥5 poli resta aperto; non è una dimostrazione di rango≥23 su Q o C. C104 e C110 coprono gli ordini arbitrari con ≤3 poli e la combinazione di un'orbita polare più un cubo. Rimangono quattro cubi polari, trattati qui.

## Separazione di direzioni residue

Normalizza ogni direzione primitiva che riduce nonzero modulo2. Nessuna sua direzione residua può fare da singoletto fra i soli quattro cubi polari: per ognuno degli altri tre vettori si può scegliere una forma lineare 2-integrale che lo annulla esattamente e ha valore unità sul singoletto (sono distinti modulo2). Contrarre il tensore dei quattro cubi con queste tre forme produce il polo non cancellato, impossibile perché gli altri diciotto termini sono integrali. Restano dunque due coppie di residui, o tutti e quattro nello stesso residuo.

Con due coppie, gli assorbimenti avvengono separatamente. Scegli un polinomio prodotto di due forme lineari, che annulli i due vettori dell'altra coppia e sia unità sui due della coppia scelta. Contraendo in due fattori, resta il vettore s₁ f(a₁)a₁+s₂ f(a₂)a₂, integrale. I due ordini polari devono coincidere in k e, normalizzando i due vettori sullo stesso pivot unità, si vede che a₁≡a₂ modulo 2^k. Ne segue f(a₁)≡f(a₂) modulo 2^k, quindi s₁+s₂ è integrale. L'intero tensore della coppia è integrale. Lo stesso vale per l'altra coppia, e la chiusura esatta C110 elimina questo caso (indipendente da k).

## Quattro cubi sullo stesso residuo: riduzione a un'algebra locale di lunghezza al più 4

Lavoriamo nel localizzato L=Z_(2). Dopo normalizzazione dei quattro fattori su una coordinata pivot unitaria, scrivi gli scalari s_i, e per ogni coordinata x la sua tupla delle valutazioni sui quattro vettori a_i. Sia R l'algebra di L contenuta in L^4 generata da queste tuple. È libera di rango al più4 (sottomodulo di L^4 su un PID). Ogni generatore si riduce alla stessa coordinata binaria in tutte e quattro le posizioni; il polinomio monico prodotto dei quattro autovalori lo annulla in R, quindi la differenza dal suo residuo binario è nilpotente nell'algebra R/2R. L'algebra binaria A così ottenuta è locale, con residuo F2 e dimensione al più4.

La forma lineare λ:R→Q che pesa le quattro valutazioni con gli scalari s_i è integrale su tutti i monomi dei generatori di grado al più3: sono coefficienti del tensore semplice sommato, usando la coordinata pivot costante 1 per completare il grado. Poiché i quattro cubi sommati sono integrali, lo sono tali valori. In A la filtrazione per grado parte da dimensione1 e può fermarsi solo quando ha generato tutta A, quindi al grado3 genera A. Per Nakayama, i monomi di grado≤3 generano R come L-modulo. Dunque λ è integrale su R e passa a F2. La riduzione del cluster è la forma simmetrica

    S(x,y,z) = λ(f_x f_y f_z),

dove f: F2^9→E⊂A è suriettivo, E contiene 1 e genera A. Poni ℓ=f(I). La slice centrale del cluster è Bs(x,y)=λ(ℓ f_x f_y). Il bersaglio B=tr(YZ) ha rango9 e gli altri sei cubi (i 12 termini noncubici sono tracefree per C100) possono fornire al più rango6. Quindi Bs ha rango almeno3 e dim E≥3. La relazione binaria diag(B)=B(I,·) impone λ(ℓ(y²+ℓ y))=0 per ogni y∈E, perché ciascun altro cubo soddisfa essa individualmente e le altre orbite sono tracefree.

## Controllo finito

Ogni algebra locale con residuo F2 e dimensione 3 o 4 è, negli aspetti necessari qui, uno dei modelli enumerati:
- prodotto nullo sul massimale; oppure massimale generato da un elemento, quindi A=F2[t]/t^n;
- in dimensione4, dimensione del massimale quadrato 1 e del cubo zero: due generatori con una matrice simmetrica bilineare 2×2 nonzero verso quella retta, tutte le sette scelte incluse.

Infatti la filtrazione del massimale scende strettamente finché non è zero; in dimensione massimale3, se il quadrato ha dimensione2, il massimale è principale. Si provano tutti gli E di dimensione≥3 che contengono 1 e generano A, tutti gli ℓ∈E e tutti i λ binari. Restano 128 modelli locali dalla verifica C112; per ciascuno Bs ha rango **esattamente3**.

La mappa binaria Q_S(Y)+Bs(Y,·) è il pullback del bilineare locale M(x,y)=λ((x²+ℓ x)y). I 614.656 possibili quattro template danno le mappe diagonali C108. Si confrontano i tipi necessari di M (rango, rango di M+M^T, span dei due supporti, diagonale nulla o no) con la mappa F del template. Per ciascuno dei 96 profili compatibili, la dimensione dello span del supporto di M è dim E−1. Si provano esattamente tutti gli isomorfismi di questo supporto sullo span del supporto di F, con le tracce assegnate, e tutti i vettori che lo completano in F2^9 con la traccia assegnata. Questo enumera tutti i pullback per f suriettivo: non si sceglie una gauge che perde possibili f. Il test B_s G B_s=B_s, dove G è la forma duale di traccia sui fattori locali, equivale qui a rango6 di B−f*Bs: l'endomorfismo B^(-1) f*Bs ha rango3, e lascia un kernel di dimensione3 in I−B^(-1) f*Bs esattamente quando è proiettore. Si conservano solo i completamenti con tale condizione necessaria per i sei cubi.

Conti: 2.496 embedding del supporto, 638.976 completamenti provati al centro, 153.600 passano il rango6, 5.376 tensori di cluster distinti nei rispettivi profili. Per ognuno dei 16 ordini delle quattro orbite si sottraggono il cluster e le quattro orbite dal tensore bersaglio, e si controlla il flattening. Su **86.016** tensor check, **zero** residui di rango di flattening ≤6. Quindi non possono restare i sei cubi richiesti. Questa ultima verifica non usa un'ottimizzazione floating point, un bound empirico o una scansione di cataloghi.

**Riproduzione:** fmm_dyadic_four_local_cube_algebras.py → C-FMM-112-four-polar-cube-local-models.json; C-FMM-113-F2-possible-diagonal-rank2-profiles.json contiene i profili con rango diagonale ≤2 ricavati da C108; fmm_binary_cyclic_four_coalescent.py → C-FMM-114-F2-four-coalescent-cubes.json. I controlli delle coppie sono C110; l'ostruzione finale sul flattening si applica al tensore completo, non a una sua maschera.
