# C-FMM-42 · Interleaving esatto di due orientazioni rettangolari

**Costruzione positiva nuova nel ramo:** una singola sorgente bivariata Full×Full, sinistro di lunghezze (a,a) e destro di lunghezze `(K L,K L)`, calcola esattamente `2K²` prodotti indipendenti sul destro con A comune, K² orientati Full×Mid e K² Mid×Full. Qui `d=a−1`, `s=b+d`, `L=s+b`, K≥1. Ogni bersaglio ha seconda lunghezza b nelle sue primitive; i due tipi hanno destri (b,s)/(s,b) e uscite (s,b)/(b,s). Non servono interpolazione, divisioni, correzioni, prodotti supplementari o degenerazione. Funziona su qualunque campo.

Il rettangolo di input della sorgente è la matrice di coefficienti su `[0,K L)²`; A ha coefficienti qualunque, **non** è richiesto che A(x,y) si spezzi come separabile. Convoluzione bivariata coincide con il tensore delle due primitive. Usiamo questi offset:

```
T_ij=(iL, jL+b)   per Full_x × Mid_y,     0≤i,j<K.
U_ij=(iL+b, jL)   per Mid_x × Full_y,     0≤i,j<K.
```

Colloca all'offset ogni destro indipendente e passa la somma. Leggi nella sua finestra le coordinate Full da 0 a s−1 e le Mid da d a s−1; i prodotti sorgente sono calcolati una sola volta. Le origini sono tutte nonnegative e ogni destro entra esattamente in `[0,KL)²`.

## Separazione geometrica esatta

I prodotti e le finestre possono essere controllati come rettangoli di supporti cartesiani:

```
T: supporto prodotto [0,s)×[0,s+d); finestra [0,s)×[d,s).
U: supporto prodotto [0,s+d)×[0,s); finestra [d,s)×[0,s).
```

Due tile dello stesso tipo con passo L≥s hanno nella prima coordinata che cambia uno shift ≥s; ciò separa il supporto dalla finestra del vicino in entrambi i versi. Per due tile di tipo opposto, prendi T all'origine e U ad offset relativo `(r,t)`. Allora `r∈b+L Z` e `t∈−b+L Z`, per cui

```
r ≥ b oppure r ≤ −s: [0,s) ∩ [r+d,r+s) = ∅;
t ≥ s oppure t ≤ −b: [d,s) ∩ [t,t+s) = ∅.
```

La prima separa il supporto di T dalla finestra U **in x**; la seconda separa il supporto di U dalla finestra T **in y**. Vale simultaneamente per tutte le coppie, incluse diagonali e bordi. Si può dunque intercalare esattamente, e non trattare le due tipologie come regioni separate.

## Confronto di densità, tensorizzazione, e limiti

Una griglia non intercalata con passo s ospita `floor(KL/s)^2` tile, anche se ogni tile riceve una delle due orientazioni. Il nostro rapporto di capacità a grandi K è

```
2 s²/(s+b)²,
```

strettamente >1 quando `b/s<sqrt(2)−1`, ossia `a>1+sqrt(2)b), e tende a 2 quando b/a→0. Nel locale a=b non guadagna. Il confronto è con una griglia di celle non sovrapposte, non con tutti i packing esistenti o con l'esponente noto. Non usa l'ipotesi a≪b di C32 (qui anzi si guadagna per destri più corti).

Tensorizza p volte, sempre con condivisione dello stesso A multivariato. Il lemma per ogni coppia agisce linearmente e quindi non presuppone che A o i destri siano tensori puri: su basi monomiali la separazione si fattorizza. Risultano `(2K²)^p` prodotti da una sorgente Full in tutti i 2p assi, ogni bersaglio avendo esattamente una coordinata Mid per coppia e perciò p Mid in totale. I `2^p` tipi bilanciati sono tutti equipopolati (K^{2p}). Il rapporto rispetto alle griglie di celle si amplifica alla p. Applicare questa identità a una ricorrenza FMM richiederebbe ancora comporre la sorgente completamente Full con una ricetta competitiva e riportare i tipi al round seguente: non abbiamo dimostrato un miglioramento di ω o della frontiera rettangolare.

## Griglia monotona bilanciata generale (senza sovrapposizione)

In m dimensioni si possono anche assegnare a tutte le celle di una griglia con passo s un tipo bilanciato con esattamente h coordinate Mid, scegliendo in ogni cella t le h coordinate di valore massimo di t, con precedenza fissa a parità. Un supporto t può raggiungere la finestra u soltanto se `u−t∈{0,1}^m` e in ogni coordinata aumentata t era Mid ma u Full; ciò è impossibile perché incrementando soltanto coordinate già fra le h maggiori esse non cessano di esserlo. Questa regola ha densità unitaria anche con molti tipi e nessun separatore vuoto. Sulle celle in cui tutte le coordinate sono distinte, ogni tipo h ha esattamente `binom(k,m) h! (m−h)!` celle se gli assi hanno k posizioni, quindi si ottiene un inventario esattamente equipopolato con perdita relativa ≤m(m−1)/(2k). L'interleaving sopra mantiene una densità maggiore in un regime non bilanciato, senza condizioni di pareggio.

## C42b · Tutte le orientazioni bilanciate, e anche sorgenti miste

L'interleaving bidimensionale è un caso della seguente regola più forte. In r assi con una sorgente di tipo fissato **qualsiasi** (Full/Mid asse per asse), seconda lunghezza `K L` per asse e sinistro comune A, si ottengono esattamente

```
               binom(r,h) K^r
```

bersagli, tutti i tipi di peso Mid h, ciascuno con K^r destri indipendenti. In particolare si può usare come sorgente un tipo canonico bilanciato invece della sorgente tutta Full; il packing è valido con A multivariata arbitraria (non separabile).

In un asse sorgente Full usa il gadget a due etichette: Full_i con offset iL, Mid_i con offset iL+b. Dalla prova geometrica, ogni blocco input Full_i→output Mid_j è **zero per tutti** i,j, e i blocchi di uguale tipo sono diagonali rispetto a i=j. In un asse sorgente Mid usa il gadget duale: scambia encoder/decoder trasposti (e le involuzioni di coordinate che scambiano Full e Mid). Questo lascia ancora zero il blocco da **input Full a output Mid**: la trasposizione inverte la direzione e lo scambio dei tipi la inverte un'altra volta. Qualsiasi incrocio fra due parole di tipo diverso dello stesso peso h possiede un asse da input Full a output Mid, e quindi è zero. Incroci fra parole con tipo uguale ma indici diversi sono zero per la diagonale locale. I blocchi diagonali sono esattamente i bersagli. Il tensore delle mappe sui singoli assi esteso linearmente funziona su A e destri arbitrari, non soltanto sui puri; la formulazione come blocchi garantisce la correttezza anche quando si traspongono solo alcuni assi.

Si può aggiungere **una** cella locale del tipo sorgente stesso: per sorgente Full, Full_K a offset KL, ponendo lunghezza di ingresso sorgente `K L+b`; dualmente per sorgente Mid. Allora si hanno K+1 indici di tipo concorde e K indici discordi, con gli stessi zeri. Per sorgente bilanciata su 2p assi la capacità bilanciata è il coefficiente

```
[x^p] ((K+1)+K x)^p (K+(K+1) x)^p.
```

Per K=1 i conteggi sono 2 concordi e 1 discorde per asse, e l'aggiornamento `b'=a+3b−1` coincide con C07/C10 quando c=1: fornisce un modello geometrico alternativo del mezzo turno esatto bilanciato, **non** un miglioramento asintotico su C10. Per K>1 l'amplificazione amplia la famiglia di tiling ma non mostra un miglioramento di ω.

Con tipo bilanciato h=r/2 e r pari, il rapporto di capacità per grandi K rispetto alla griglia a una tile per cella s è ora

```
binom(r,r/2) (s/(s+b))^r
  ≍ (2s/(s+b))^r / sqrt(r).
```

Questo è un **guadagno esponenziale nel numero di assi anche quando a=b>1**, contro la griglia, perché 2s/(s+b)>1: l'interleaving a sole coppie perdeva molti tipi. È coerente con il vincolo di dimensione destra: il rapporto destra bersaglio/destra sorgente è `binom(r,r/2) (sqrt(bs)/(s+b))^r≤1`. Non confondere tale guadagno geometrico di densità con un confronto contro il packing non geometrico Pass o con un esponente MM.

**Audit esatto.** `python3 fmm_interleaved_ground_audit.py` riconta 349.152 coordinate monomiali per C41, 737.660 coordinate per 560 gadget locali C42, e 32.000 coefficienti tensoriali campionati (21.824 fuori diagonale), incluse trasposizioni parziali e cella extra. Output `C-FMM-42-interleaving-audit.json`. La prova geometrica/blocchi è generale, l'audit è un controllo di implementazione.
