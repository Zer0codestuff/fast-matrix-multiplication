# C584 · Doppio P W4: parametrizzazione dei kernel, vincoli lineari e stato costruttivo

Residuo C503/C510: p7 F2 split h_out=0, due triple sul P grande, cubo sul Q piccolo; entrambi i kernel K,L dim2, proiezioni nondegeneri in R=sl₂, K∩L=0. Scrivi r=(r_R,φ(r_R),0) e s=(s_R,0,ψ(s_R)); β_Q puro. Esattamente 2 coppie Q-attive, con sinistre in Y* e destre X*, e 3 P-only.

## Parametrizzazione geometrica

Dopo assorbire radici cubiche delle Γ_i nel Fourier, ogni immagine K̂,L̂ è un piano Fermat «due cappi» o «scambiato». Nel primo caso due rapporti sono scelti in {1,ω,ω²}, nel secondo Γ₁=Γ₂=1 e ci sono tre fasi; C503. H sullo spazio Fourier 4D ha i due blocchi pesati. `U=[H^T K̂,H L̂]` invertibile perché le due immagini covarianti su D sono disgiunte. Fissati K,L come matrici di base, `M^T=[β_P^T K,β_P L] U⁻¹` è l'unica mappa dati i quattro covettori. Per verificare `M K=K̂`, `M L=L̂` bastano tre equazioni di Gram: sulle proiezioni R di K e L i quadratici sono quelli di H su K̂ e L̂; il cross è `⟨r_R,s_R⟩+φ(r_R)·ψ(s_R)=H(k̂,l̂)`. Per φ invertibile, questo determina ψ. Resta una rotazione complessa 3D della base di L su R, quattro entrate di φ, e la Γ libera se entrambi sono cappi. Vale esclusa la carta φ singolare; nessuna affermazione di esaustività della numerica.

## Due condizioni ulteriori per un replay vero

Le 3 P-only hanno supporti sinistro e destro A_P,B_P ottenibili rispettivamente dalle colonne di `S_P| (R+Y)` e dalle righe di `S_P| (R+X)`, usando l'indipendenza delle cinque famiglie. L'obiettivo rilassato C581 ammette l'intero blocco `A_P⊗B_P` (dim9) e l'intero `Y*⊗X*` (dim4), e solve lineare per le centrali.</n
Per K con base k₁,k₂ nelle due coordinate Fermat, **ogni Fourier ristretto a K vede al più uno dei due vettori**. Quindi per y∈R+X il contributo centrato misto a (k₁,k₂,y) è zero, e la vera somma `tr(k₁k₂y)+tr(k₂k₁y)` è zero: il prodotto dei due blocchi sl₂ in somma simmetrica è scalare nel blocco P, e tutte le altre parti viste da y sono nulle. Poiché y annulla le sinistre Q e le tre sinistre P-only sono indipendenti già su R+X, segue per ogni P-only `g_j(k₁)b_j(k₂)+g_j(k₂)b_j(k₁)=0`. Duale per L, `g_j(l₁)a_j(l₂)+g_j(l₂)a_j(l₁)=0`. Dunque, quando b_j(K) nonzero, g_j(K) è a scala la riflessione diagonale del vettore b_j(K); analogo per L. Queste relazioni non assumono g_j(K/L) nonzero.

Per φ e ψ invertibili, prendi lift t(q) in ann A_P con componente Y=q, e z(p) in ann B_P con componente X=p. Definisci le matrici 2×2 su X,Y da `q^T W_s p = R(r(p),s,t(q))` per s∈K (r(p)∈K, φ(r_R)=p), e `q^T V_s p=R(s,r(q),z(p))` per s∈L, rispettivamente. R è il residuo vero meno due cubiche centrate. Nei primi due argomenti del primo caso K uccide le due gambe sinistre, e il lift ann. A_P lascia solo g_j(s)·a_j(t)·b_j(r) dal gruppo Q. Dualmente nel secondo. Il pairing puro β_Q normalizza il duale dei due fattori Q, quindi queste quattro matrici (per basi di K,L) e `t(q)^T S_P z(p)` devono essere simultaneamente diagonalizzabili. Le loro parti traceless devono quindi avere span di dimensione al più 1. C582 scansiona questi commutatori come ulteriore condizione necessaria.

## Stato scouting

- C581: 234 campioni iniziali e 78 coppie geometricamente ammissibili. Minimi rilassati piccoli accompagnati da degenerazioni numeriche; nessuna formula verificata.
- C582: migliore fin qui `0,0004649`, ma due singolari di M sono soltanto `9,0e−4,1,57e−4` e le proiezioni esterne φ,ψ entrambe quasi nulle. Tende alla frontiera W<4 che è già esclusa esattamente; **non** evidenza di formula.
- C583: tentativo in corso sulle vere cinque coppie con gauge GL3 sul blocco P e fattorizzazione del blocco Q, uccidendo i limiti singolari con barriera morbida (non una prova).
