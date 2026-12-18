# FMM-F21. Uno schema intero esatto a 49 moltiplicazioni, con 32 prodotti DPS 201 congelati

**Risultato:** il residuo intero 8×8×8 di F08 ha una decomposizione di rango **17 su Z**. Reinserendo i 32 prodotti interi di DPS 201, lasciati nelle loro posizioni native, si ottiene uno schema di rango **49 su Z** per il tensore 4×4×4. Nei fattori ambientali i coefficienti sono nell'intervallo ([-2,2]), con 826 entrate nonzero. Non è un lower bound, non dimostra rango minimo e non attribuisce un primato bibliografico.

## Genesi e riproduzione

1. Un algoritmo greedy binario toglie una contrazione a basso rango, scompone la relativa matrice in fattori rank1, poi sceglie indipendentemente una base di contrazioni residue di costo basso modulo lo span di quei fattori. Ogni cambio di base C è invertito e verificato. Il seme rank18 qui riprodotto è emerso all'iterazione 7; controllo diretto delle 512 equazioni.
2. Una passeggiata di flip binari esatti, con espansioni di un singolo termine e riduzioni, raggiunge rank17 all'iterazione 1017. Verificato indipendentemente di nuovo sulle 512 equazioni. Questa riduzione è un certificato positivo; non dice nulla su rank16.
3. Il Jacobiano mod2 in questo rank17 ha rango 370. Fissando ad 1 due coordinate dispari (A e B) per termine si rimuovono i 34 riscalamenti. Restano quattro coordinate geometriche libere, agli indici piatti `325,334,335,406` (0-based in ordine termini, modalità, coordinate). Fissandole a `(-1,1,-1,1)`, il lift lineare 2-adico fino a mod 16 ricostruisce già i **coefficienti interi esatti** nel rappresentante centrato. Verificare su Z, non soltanto mod16, è essenziale. Lasciando invece tutti i valori geometrici a 1 nella cella normalizzata non si aveva questo risultato.
4. Le tre immersioni unimodulari di F08 e il reinserimento dei 32 termini danno il file ambientale. Il verificatore Python indipendente riaccumula tutte le 4096 coordinate del tensore 4×4×4 su Z. Il verificatore C++ del progetto riporta anche `denominator:1`, `violations:0` e tre prove noncommutative.

## Dati e comandi

Il file principale è `rank48-public/4x4x4_48_201_verified_anchored_integer_rank49_FMMQ1.txt.gz`; l'altra serializzazione è `rank48-public/4x4x4_48_201_verified_anchored_integer_rank49.json`. Il fattorizzatore ridotto è `rank48-public/4x4x4_48_201_residual_rank17_binary_verified_flip_gauge0_integral.json`; il seme binario ed il report di verifica sono adiacenti.

```sh
p=rank48-public/4x4x4_48_201_residual_rank17_binary_verified_flip.json
python3 -B rank48-public/residual_rank17_integral_search.py 4x4x4_48_201 "$p" 3 10 0
python3 -B rank48-public/finalize_residual_rank17_integral.py 4x4x4_48_201 \
  rank48-public/4x4x4_48_201_residual_rank17_binary_verified_flip_gauge0_integral.json
./audit_user_fmm_verifier.run rank48-public/4x4x4_48_201_verified_anchored_integer_rank49_FMMQ1.txt.gz
```

Per ripetere la generazione del seme, compilare `residual_greedy_binary_upper.cpp` e `residual_binary_flip_walk.cpp` con `clang++ -O3 -std=c++17` e usare gli input `residual_greedy_binary_upper_201.in` e `residual_binary_flip_201_seeds.in`, parametri rispettivamente `1000 32` e `55000000 2 17000 572118`.

Il risultato non risolve la ricerca sul rango48 intero; resta attivo il tentativo di trovarlo e di ridurre il costo additivo dello schema rango49.

## Altre verifiche e implementazioni

- La signature dei ranghi proiettivi dei fattori contiene triple miste e ranghi 3 (inclusa una tripla (3,3,3)); non è isotopo a Strassen iterato, che ha solo (1,1,1)×36, (2,2,2)×12 e (4,4,4)×1. Il numero 49 in sé è noto; il risultato è il completamento ancorato non ricorsivo qui certificato, non un nuovo upper bound sul numero globale di prodotti.
- Fra 148 celle binarie distinte a 17 termini, tutte con lo stesso rango di Jacobiano 370 e tutti i lift mod4 compatibili, la scansione con normalizzazioni fissate trova 80 celle con lift interi; è una ricerca di punti e non conta le classi di equivalenza.
- Un'isotopia comune del certificato ancorato dà 597 nonzero e 247 addizioni/sottrazioni. Un'altra soluzione intera verificata della popolazione ne dà **594 e 233**, distribuite 67+68+98. Il file `rank48-public/4x4x4_48_201_integer_rank49_population_best_circuit_FMMQ1.txt.gz` e il JSON con circuito sono riproducibili; l'isotopia non lascia intatti i 32 fattori letterali. Non si sostiene che costi additivi di 233 battano Strassen iterato.

Implementazione del circuito in `rank48-public/astra_integer_rank49_circuit.hpp`, con soli 49 prodotti. Le 233 addizioni/sottrazioni contano porte con fili a segno, non istruzioni macchina: una rappresentazione che materializza le negazioni può avere un costo diverso. Compilazione e prova riproducibili con `test_astra_integer_rank49_circuit.cpp`: 1.000 input scalari e 1.000 a blocchi 2×2 noncommutativi hanno coinciso esattamente con il prodotto scolastico.
