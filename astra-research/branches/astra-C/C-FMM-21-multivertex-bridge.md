# C-FMM-21. Due ponti di bordo simultanei: valido, non competitivo nei due pilot

I vincoli della prova simbolica C17 si possono imporre contemporaneamente a entrambi i vertici r=2,3, anche se il pacchetto naturale di tutti i pivot singoli ha i due difetti skew del C04. `multi_vertex_bridge.py` mette in testa tutti gli `S` di riga/ancora e `p_sr` (A), tutti i `Q` di colonna e `P_r0` (C), e gli altri pivot nella coda opzionale. Completa con le forme residue, risolve l'esatta inversione su Q, e controlla che **tutti** i pivot obbligatori siano annullati, compresi quelli non scelti direttamente. Taglia entrambe le α e β nelle gambe giuste. In entrambi i casi tutti e cinque i termini del C17 sono sopravvissuti per entrambi i vertici, e ciascuna sostituzione è stata verificata localmente prima del salvataggio.

| Formato | dopo i tagli | dopo i due ponti | dopo il rango delle classi | migliore C17 |
|---|---:|---:|---:|---:|
| 18×22×22 | 4778 | 4776 | 4770 | 4768 |
| 20×24×24 | 6092 | 6090 | 6084 | 6082 |

I due output sono verificati integralmente, 208.609.344 equazioni Brent e 6 prove blocco, ma sono **dominati** e non appartengono al conteggio dei limiti nuovi. Un tentativo a coppie dei due gauge residui per N=22 non è sceso sotto 4770 nel budget esplorato; non è una prova di ottimalità. La scansione successiva dei 29 file non ridotti nel primo passaggio, ammettendo anche classi con più di due termini negli ultimi 640 posti, non ha aggiunto formati.
