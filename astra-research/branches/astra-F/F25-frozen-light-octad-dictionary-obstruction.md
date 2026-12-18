# FMM-F25. Ostruzione esatta al rango16 con un ottetto leggero della nuova famiglia rank17

Ambito: residuo 201 su F2; un ottetto leggero è un insieme di otto prodotti che attivano una contrazione invertibile. I suoi fattori A/B sono basi duali per tale slice. **Nessun rango16 può mantenere gli otto prodotti matriciali A⊗B di un ottetto leggero della nuova orbita rank17**, neanche lasciando C e gli altri otto prodotti completamente liberi. Questo non è un lower bound globale di rango17.

Le 148 celle binarie campionate appartengono tutte alla stessa orbita di taglia192. Un punto ha 34 slice leggere invertibili in ciascuna modalità. Con i trasporti certificati di F24 ho testato 204 rappresentanti che coprono i modi e tutte le permutazioni (compresa l'eventuale trasposizione); la simmetria residua non impone fattori al risultato fuori da quell'ottetto.

## Dizionario lineare completo

Sia D lo span 8D dei prodotti matriciali A⊗B dell'ottetto fissato e W lo span delle otto slice risultanti dal tensore residuo. Pongo H=D+W, di dimensione d. La fattorizzazione cercata equivale a trovare altri ≤8 prodotti rank1 il cui span aggiunto a D contenga H. In tal caso la ricostruzione delle coordinate C è puramente lineare e l'ottetto è leggero perché la slice scelta ha già una rappresentazione unica sugli otto prodotti fissati. La condizione di inclusione, più debole dell'ottetto leggero con coefficienti prefissati, è sufficiente per escludere.

Si enumerano tutte le 65.025 matrici rank1 nonzero e si raggruppano per sindrome in Mat(8,F2)/H. Le sindromi degli extra generano un sottospazio di dimensione ≤16−d. Per un sottospazio candidato di dimensione q, i generatori sono sufficienti se e solo se lo span di D e delle matrici nei bucket di tale sottospazio ha rango d+q, perché questo è il rango massimo dello spazio che le contiene. Questa verifica è esatta, indipendente dal SAT. I ristretti casi testati hanno d=15 (78), d=14 (114), d=13 (12).

- d=15: si prova il bucket 0 e ogni singolo bucket nonzero.
- d=14: oltre a quelli, una coppia di sindromi genera tre bucket nonzero. Il rango dopo il bucket 0 è al più 10, quindi occorrono almeno sei incrementi: o due bucket hanno ciascuno incremento ≥2, o uno ≥4. Si enumerano tutte queste coppie con il relativo terzo bucket.
- d=13: il rango dopo il bucket 0 è esattamente 8, quindi fra i sette bucket nonzero dev'esserci un bucket con incremento ≥2. Dopo aver fissato una sua sindrome, si passa al quoziente per tale retta e si esaminano i tre coset di un piano. Si selezionano rappresentanti usando l'upper bound di rango dato dagli incrementi dei coset, e si verifica poi lo span senza rilassamenti. I sottospazi di dimensioni inferiori sono inclusi nella verifica.

I conteggi e le assenze di soluzione sono riproducibili usando `residual_frozen_octad_orbit_representatives_201.in` e i tre eseguibili `residual_frozen_octad_dictionary{,2,3}`. Le perturbazioni casuali di ulteriori ottetti sono separate da questo risultato esatto. C'è anche una ricerca completamente separata su un pool di 1491 direzioni rank1 note: SAT limitato **UNKNOWN**, nessun verdetto generale.

I tre test con gli ottetti canonici per tutti i modi sono nei log `residual_frozen_octad_orbit_representatives_201_{fast,2,3}.log`. L'esclusione si può estendere anche a tutti gli ottetti di dimensione H=13, non solo quelli del seme rank17: F26.
