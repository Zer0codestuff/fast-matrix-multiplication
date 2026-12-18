# C-FMM-62 · Lunghezza Klein-equivariante di MM3 = 23 per l'azione interna di Laderman

**Teorema assistito dal calcolo, con il perimetro preciso.** Su ℂ (quindi anche su ℚ), la minima lunghezza di una decomposizione di MM3 in tensori semplici che sia una unione di orbite per la specifica azione Klein interna di Laderman è **23**. L'azione è quella con due vertici cambiati da una trasposizione per ciascun elemento non identità, o equivalentemente, in basi di autovettori, con un piano di carattere 0 e una retta il cui carattere nonzero è diverso in ciascuno dei tre vertici. Sono ammessi vettori densi complessi, permutazioni di termini, cancellazioni e tutte le possibili firme di orbite. Non si presume monomialità.

Il limite superiore 23 è la nota decomposizione di Laderman; la simmetria è nota, ad es. [Symmetries of matrix multiplication algorithms I](https://arxiv.org/abs/1508.01110) e [Laderman matrix multiplication algorithm can be constructed using Strassen algorithm and related tensor's isotropies](https://arxiv.org/abs/1703.08298). Il contributo del ramo è l'esclusione condizionata di una formula più corta per questa azione, non un nuovo upper bound/rango non condizionato e non una certificazione Lean.

## Partizione esaustiva delle firme

Per n=22 scrivi `4u+2v+w=22`, dove u,v,w contano orbite di taglia4,2,1. Il cubo dei pattern veri ha ranghi (peso0,1,2,3)=(7,4,2,1), con molteplicità 1,3,3,1. Una libera può contribuire in tutto il cubo; una coppia in un bordo (al più due vertici); un fisso ad un vertice. Quindi u=0 richiede almeno26, u≥6 costa già24. I restanti:

| u | Chiusura |
|--:|:--|
| 1,5 | C50, saturazione di cubo e indipendenza dei pattern minimi / Strassen. |
| 4 | C49/C52–C54: crollo dei due span sul grado mancante, incluso grado zero con più di sette proiettati. |
| 3 | C57/C58: filtro di 1.600 profili; forma normale C56 e piccolo+fisso escludono tutti i residui. C56 usa eliminazione simbolica in otto assegnazioni (16 branche generiche e 12 speciali), nessun floating point. |
| 2, v=0,1,2,7 | C51, rilassamento SAT iniziale UNSAT, con dump per ciascuna firma. |
| 2, v=3,4,5,6 | C62, rilassamento SAT rinforzato UNSAT in entrambe le codifiche dopo i tagli necessari C53/C57/C59/C60. |

Per lunghezze <22, se la lunghezza è dispari esiste almeno un fisso, che si può spezzare in due multipli non nulli distinti preservando l'azione. Una volta pari, si può aggiungere una coppia di fissi opposti fino a 22. Quindi l'esclusione a 22 implica l'esclusione anche delle lunghezze minori. L'audit Laderman C49 verifica coefficientwise le 729 entrate e i suoi quattro cambi di base Klein, per cui 23 è raggiunto.

## Che cosa controllano i quattro UNSAT finali

Sono istanze di **necessità**, non equazioni polinomiali risolte tacciamente. Si mantiene per ogni seme l'insieme dei gradi nonnulli del proprio fattore e la proporzionalità delle rette nello stesso fattore/grado. Ogni termine vero impone il rango minimo di quel pattern, le dimensioni delle proiezioni e almeno quel rango in classi di prodotti sui due fattori (si possono fondere prodotti proporzionali nello stesso paio di modi). Le somme zero di due/tre/quattro semplici forniscono gli obblighi di collinearità spiegati in C51; si impongono anche transitività e gradi scalari. Quando il grado0 ha esattamente sette proiettati, le sette etichette sono una permutazione dei termini Strassen per il teorema di de Groote. Su un pattern nullo con un fattore grado0, le colonne Strassen attive impongono:
- se una colonna è essenziale in quel sottoinsieme e nessun seme non etichettato contribuisce, il prodotto non si annulla;
- se la matrice di colonne etichettate ha rango d su l colonne e ci sono k altri addendi, il corrispondente span vettoriale deve avere dimensione ≤l−d+k (ineguaglianza di Sylvester), quindi quando questa quantità è 1 tutti i vettori etichettati sono proporzionali.

Si filtrano inoltre i profili (u,u0,s0,j) per il necessario budget C57. Si rimuove il caso di tutte le piccole attive, già escluso da C59–C60 nel residuo u=2, e s0=7 con tutte le libere attive (C53). Nessun uso di stime numeriche o di ricerca euristica per dichiarare UNSAT. I primi pilot non allineati usavano 1↔2 rispetto al template Laderman; qui si usano **soltanto** i rerun allineati e la calibrazione ancorata sull'identità nota.

## Riproduzione

Tutti i file sono nel ramo C. Eseguire con Python, NumPy/SymPy e Z3 (runtime usato Z3 5.5.0). I seed e prove complementari sono elencati nei file C49–C61 e in READ-ME-FIRST.md.

1. `python3 fmm_laderman_internal.py` verifica il testimone superiore e la sua azione interna (aritmetica intera).
2. `python3 fmm_v4_resource_general.py` rigenera l'input necessario C57. `fmm_v4_threefree_certificate_verify.py` controlla anche la tabella C56 già salvata; il suo generatore e i check esatti di specializzazione sono indicati in C56.
3. `python3 fmm_v4_sat_tight.py --budget 23 --u 4 --v 3 --out calibration.json --labels --anchor-laderman` e analogamente col file `fmm_v4_sat_bool.py`: **SAT ancorato** a ogni supporto e a ogni retta effettiva di Laderman, non un generico esito sat.
4. Per v=3,4,5,6 lanciare `python3 fmm_v4_sat_tight.py --u 2 --v V --out checked.json --resource --labels --ms 180000` e ripetere col file `fmm_v4_sat_bool.py`. I quattro casi sono **UNSAT** in entrambe le codifiche: una usa interi/pseudo-booleani, l'altra Booleane/pseudo-booleani con backend SAT. Il dump è `C-FMM-62-v4-final-aligned-2-V-W.smt2.gz` e `C-FMM-62-v4-bool-2-V-W.smt2.gz`, con W=14−2V; si possono ricaricare dal solo file con `fmm_v4_replay_smt.py` o un solver SMT compatibile. Le istanze hanno un limite alto solo per comodità: nessun unknown è utilizzato nella prova.
5. Le quattro firme escluse dal rilassamento più debole sono `C-FMM-51-v4-unsat-2-*.smt2.gz`. Quel modello non usa le etichette Strassen né il budget C57, quindi scegliere la convenzione 1↔2 non vi cambia alcun requisito.

**Cosa resta:** altre azioni di simmetria, decomposizioni non chiuse in orbite, e *border rank* non sono decisi da C62. In particolare non si può dedurre `R_ℚ(MM3)=23` senza l'ipotesi Klein.
