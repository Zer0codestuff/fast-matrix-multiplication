# C-FMM-178 · Nessun quartetto di atomi ortogonali che annulli uno slot tetraedrale

In caratteristica zero, per qualsiasi tensore simmetrico tetraedrale `T=T0+Σ H_i`, `H_i∈S³(U_i)`, esistono al più tre atomi cubici ortogonali nella dualità di traccia che annullino un dato slot U_i. Per atomo si intende un covettore e con tr(e)=1 e `T(e^#,·,·)=e⊗e`. Per coniugazione ciclica basta U₀.

## Calcolo esatto

La contrazione di H_i appartiene a S²(U_i), quindi condizione necessaria:

    e² − T0(e^#,·,·) ∈ Σ_i S² U_i,   tr(e)=1,   U₀ B⁻¹e=0.

C177 calcola la base di Gröbner sui coefficienti matriciali row-major (indici zero-based), dopo porre `e8=1−e0−e4`. Le 24 equazioni necessarie lasciano precisamente (come sovrainsieme sufficiente all'esclusione) i tre punti isolati

    A=(0,1,−1,0,1,−1,0,0,0)
    B=(1,−1,0,0,0,0,0,0,0)
    C=(0,0,1,0,0,1,0,0,1)

e la famiglia D(u,v)=(1,0,0,u,0,0,v,0,0). Per leggere la lista dalla base esatta: `e4∈{0,1}`; se e4=1, le altre relazioni danno A; se e4=0, `e1∈{0,−1}`, `e5∈{0,1}`, e1 e5=0. Le due scelte nonzero danno B,C e la terza lascia D(u,v).

A,B,C sono ortogonali tra loro. Qualsiasi coppia D(u,v),D(u',v') ha pairing 1, quindi al più un D è permesso. I tre pairing di D con A,B,C sono rispettivamente u−v, 1−u, v; non si annullano simultaneamente. Nessun quartetto.

Riproduzione: fmm_tetrahedral_possible_boolean_atoms.py --ann-slot 0 --out C-FMM-177-tetrahedral-atom-on-slot-annihilator.json. Il test non presume che ogni punto necessario sia effettivamente realizzabile dopo la correzione; un sovrainsieme basta per negare il quartetto.

## Applicazione a sei orbite + quattro cubi

Se i sei wedge sono veri e precisamente tre sono trace-active con **tutti e tre i piani traceless coincidenti**, essi si combinano in un singolo wedge traceless nonzero (dimensione Cartan minima4), dunque si ritorna a un tetraedro. I tre slot attivi sono supportati congiuntamente in A di dimensione al più5 (piano comune + tre direzioni active); il loro wedge fuso U sta in A. La loro slice centrale deve avere rango5, poiché i quattro cubi devono completare fino a 9. Dunque dim A=5 e, poiché la correzione di rango5 riduce il rango residuo a4, essa è proiettore onto A. Le quattro cubiche regolari sono tutte attive, indipendenti ed ortogonali ad A (e tra loro) per la necessaria uguaglianza di rango. Una volta normalizzate a traccia1, sono quattro atomi ortogonali che annullano U. Contraddizione.

Lo stesso argomento vale per un wedge nullo e due wedge attivi scissi quando il loro supporto congiunto (incluso lo slot a wedge nullo) ha dimensione al più5. Non copre il supporto 6D, i tre piani traceless distinti, né altri valori di m.
