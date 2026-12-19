# FMM-F49. Una cornice globale comune ai cinque rank47, 1.715 classi binarie rank48 senza lift

**Set di fatti verificati su F₂ e modulo4, non rango 48 su Z.** Nei tre span di dyad tra coppie di modi di ciascuno di AT47, KM47, C3, C4 e C5, i 47 dyad pubblici sono linearmente indipendenti. Due degli span hanno esattamente questi 47 punti di rango uno. Il terzo ne ha 48: l'unico extra E è la somma di tutti i 47 dyad, e i due fattori di E sono entrambi distinti da tutti i fattori vecchi nei rispettivi modi. L'enumerazione di tutte le 65.535 direzioni per span (983.025 nei quindici) usa un quoziente duale compresso senza falsi scarti, risolve il kernel per il secondo fattore e ricontrolla ogni testimone nello span pieno.

## Famiglia affine di algoritmi binari

Scrivendo T=Σᵢ Dᵢ⊗cᵢ, per ogni x in F₂¹⁶ vale

    T = Σᵢ Dᵢ⊗(cᵢ+x) + E⊗x .

Per x≠0 e x diverso da tutti i 47 cᵢ si ottengono 65.488 decomposizioni binarie a **48**, ciascuna con tutti e 48 i fattori distinti in ciascun modo, quindi isolate nel grafo dei flip a fattore condiviso. Per x=cⱼ si ottiene invece un nuovo schema a 47 termini (si omette Dⱼ).

Tutti e cinque i seed hanno la stessa cornice di 48 dyad a meno di isotopia, dopo rotazione ciclica. Abbiamo verificato costruttivamente tutte le identificazioni standard nella cornice: si fissano due somme invertibili sentinella (una per ciascuna marginale), si enumera GL₄(F₂) sulla base condivisa e si ricostruiscono univocamente le altre due basi dai bersagli delle sentinelle. Il programma prova anche swap con trasposizione. Sui 48 centri, gli esiti formano cinque orbite 4,24,12,4,4, rappresentate da AT47, KM47, C3, C4, C5; l'orbita di KM47 si divide in 12+12 se non si usa la trasposizione. Non si pretende unicità assoluta delle cinque classi rank47 al di fuori della cornice.

I due altri span accoppiati hanno dimensione **48 per tutti i 65.488 parametri regolari** (scansione esatta Gray), mentre lo span distinguibile della cornice ha dimensione 47. Dunque tra questi algoritmi ogni isotopia standard o parastrofe ammessa deve rispettare quel modo e corrisponde a uno dei 48 cambi affini di parametro ricostruiti dalla cornice. Le orbite regolari hanno conteggio per taglia {4:13, 8:16, 12:79, 16:4, 24:527, 48:1076}: **1.715 classi** sotto queste operazioni. Non è una pretesa di primato o di nuova classe rispetto a fonti non confrontate.

## Esclusione 2-adica integrale

Scegliamo come baseline intera le forme pubbliche Dᵢ, E a coefficienti 0/1 e i fattori cᵢ−x nei termini vecchi, x nel nuovo. La variazione intera della baseline è (E−Σᵢ Dᵢ)⊗x, il cui coefficiente A⊗B è pari. Il carry modulo 2 varia perciò solo nella fetta di direzione x. Anche lo Jacobiano nuovo è contenuto nello Jacobiano originale più quella fetta: le derivate A/B dei vecchi variano nella fetta, quelle A/B del nuovo stanno nella fetta, e la derivata del nuovo in C è già nello span vecchio perché E=ΣᵢDᵢ modulo2. F41 esclude la possibilità di un lift modulo4.

Più in generale, per ciascuno dei quindici span vecchi, **ogni** possibile schema binario rank48 con tutti i dyad della coppia scelta in quello span è escluso su Z/Z₍₂₎. Quando sono disponibili solo i 47 dyad vecchi si deve scindere un prodotto. Nel caso della cornice, se E è assente accade lo stesso; se E è presente, due distinti vecchi dyad non possono essere assenti perché cᵢ sono nonnulli e distinti, e ciascuna assenza fisserebbe x ad un valore cᵢ diverso. Quindi rimangono la famiglia affine regolare o una scissione di uno switch di rango47, già equivalente ai seed di F42. Nessuna conclusione per schemi che escono da tutti questi span accoppiati.

Replay in class-seeds/arbitrary-single: all_pairspan_rankone.cpp/.py, global_pairspan_switches.py, pairframe_isotopies.cpp/.py, pairframe_orbits.py, pairframe_pairspan_dimensions.cpp. Le tabelle complete, i parametri e le mappe fra cornici sono conservati localmente.
