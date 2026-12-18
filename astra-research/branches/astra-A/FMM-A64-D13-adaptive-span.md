# A61–A64. Inviluppo adattivo continuo sul nuovo 313 D13 (35 nonintegrali / deficit44)

Il certificato D13 ha rango pieno 313 nelle tre proiezioni binarie (minori modulo 65521), e rispetto alle forme di A51 mancano (2,4,2) ranghi di contrazione. Non si ri-audita il suo cambiamento di pacchetto. Il beam A62, con geometria dei parametri 3-adici a celle finita, trova una variante dello stesso rango e dello stesso profilo 35/44 che porta questi residui a (0,3,2), senza aumentare il massimo coefficiente (12). È un criterio necessario di avanzamento, non un 34 né una de-polarizzazione ulteriore.

## Una sola ampiezza adattiva

Considera la proiezione che omette il fattore fisso del flip. Le colonne primitive originarie sono P_i. Un flip orientato sui termini p,q modifica due colonne della proiezione in direzione del medesimo prodotto incrociato z = B_q⊗C_p. Per **ogni** ampiezza razionale λ, lo span nuovo sta in E+Qz. Si satura localmente l'inviluppo a 3 indipendentemente da λ, poi si applicano i tagli di rango uno A48, ricostruiti su D13. Non si enumerano ampiezze. Nella proiezione che omette A, tutti e 30 gli inviluppi sono esclusi (A63): le contrazioni effettive non stanno nello span delle classi residue compatibili con rango uno. Se un flip fissa B o C, conserva lo span che omette A, quindi anche questa variante non apre quella proiezione.

## Tutte le ampiezze e ogni numero di mosse nello stesso modo

Poiché i gruppi che condividono A rimangono i medesimi sotto una sequenza composta solo da flip a fattore fisso A, i prodotti B⊗C restano nell'intero inviluppo delle matrici B_g⊗C_g di questi gruppi originari. È l'inviluppo dato da tutte le 313 colonne originarie più i 30 incroci. Rango razionale verificato 343; nel quoziente residuo di dimensione 41 i cinque tagli riducono a uno span generato di dimensione 38, mentre aggiungendo le contrazioni effettive si ottiene dimensione 40 (A64). Quindi persino l'intero inviluppo di 343 colonne è incompatibile con un algoritmo 3-integrale di qualunque rango. Il risultato copre anche cambi arbitrari di base simultanei nei gruppi A fissati, non solo flip semplici.

La conclusione è condizionata alla famiglia di span. Non riguarda una sequenza interlacciata nei diversi modi che possa cambiare gli span dei due fattori dentro ciascun gruppo A, né un algoritmo senza vincolo di inviluppo.

## Prossimo passo

Per un inviluppo di un singolo flip non già escluso, la famiglia degli span reali è una famiglia di iperpiani in E+Qz, data da h₀−λh₁. Nel reticolo saturo duale di rango due, le riduzioni primitive di tali righe appartengono ad al più quattro direzioni su F₃. Basta testare un rappresentante 3-adico di ciascuna direzione che si realizza e aggiornare i tagli alla nuova proiezione; nessuna enumerazione infinita di λ. Obiettivo: identificare il primo cambiamento interlacciato che apre davvero un residuo, poi forzarlo senza peggiorare il profilo dei poli.

Artefatti: `FMM-A61-D13-adaptive-span-baseline.json`, `FMM-A62-D13-adaptive-pencils.json`, `FMM-A63-D13-mode0-envelope-screen.json`, `FMM-A64-D13-mode0-full-envelope.json`.
