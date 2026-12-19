# C476 · Nessun locale di difetto zero, qualunque numero di eccezioni

Ramo p6+≤4, sei wedge veri tutti attivi, F locale 3D, h_out=0 (tutte le uscite centrali dentro F). Per qualsiasi numero e di eccezioni, almeno **quattro devono essere binarie**. Infatti le uscite cubiche e triple in F, viste come covettori, annullano il radicale R. Quindi i loro nodi centrali sono un'unica retta semisemplice, e possono aggregarsi in al più un singolo termine su F². Le ordinarie zero su F². Alder–Strassen richiede almeno cinque termini per F locale; dunque almeno quattro binarie. Ogni binaria ha fattore inattivo, uguale a scala all'uscita in F∩D=R, che annulla tutto F+D. Le forme cubiche appartengono a F e annullano D. Una tripla ha media in F, e su F×D×D aggiorna soltanto sulla retta semisemplice (in particolare non aggiorna le slice radicali). Rimangono 6−e ordinarie e al più e−4 triple.

## Locale regolare

n=E12+E23, n²=E13. Le slice β_n,β_{n²} su D² sono integralmente ordinarie. In base di vettori di D
`(H₁=diag(1,−1,0), H₂=diag(0,1,−1), E12,E23,E13,Z=E21−E32)`,
con h₁,h₂,z i relativi covettori coordinati, si calcola
`β_n=(−h₁+2h₂)⊗z+z⊗(2h₁−h₂)`, `β_{n²}=−z²`.
La prima ha rango2, quindi e≥5 impossibile. Se e=4, le due coppie ordinarie devono essere indipendenti e attive entrambe in β_n. La slice β_{n²} rank1 dovrebbe usare esattamente una delle stesse coppie; sottrarne il multiplo prescritto da β_n dovrebbe ridurre il rango. Ma in basi di supporto `(−h₁+2h₂,z)` e `(z,2h₁−h₂)`, z² è strettamente sottodiagonale. Nessun multiplo sottratto riduce il rango. Contraddizione.

## Locale compressione quadrato-zero

La slice β_I di rango4 è somma di 6−e coppie ordinarie più al più e−4 aggiornamenti tripli, ciascuno rank≤2 (la tripletta centrata 2D). Quindi rango≤(6−e)+2(e−4)=e−2. Per e=4,5 è impossibile. Per e=6 non ci sono ordinarie, e su D³ i cubi e le binarie muoiono, mentre i wedge di ogni tripla sono zero perché la media è F e le tre deviatazioni sono nel solo piano centrato di dimensione2. Ma la vera forma Cartan nonzero su D³: scegli la copia sl₂ nel blocco 2×2 complementare alla compression R=⟨E12,E13⟩. Contraddizione.

In tutti i casi h_out=0 è escluso su F locale, non solo quando e=2. Il referto non tratta h_out>0, né F duali×campo o split.
