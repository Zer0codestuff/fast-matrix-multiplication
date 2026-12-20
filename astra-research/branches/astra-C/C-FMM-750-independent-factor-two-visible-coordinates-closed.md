# C750 · Type II skew con tre fattori indipendenti: esclusi due raw attivi sull’asse per tripla

Contesto C733/C749, `F_raw=K XYZ` con X=β, Y a scala w e Z a scala g₂₀ indipendenti; l’asse X fisico visibile è il vettore coordinato Y. Le due righe raw H(Y,·),H(·,Y) sono proporzionali a X, H(Y,Y)=0. Supponi che ogni tripla abbia esattamente **due** fattori che vedono la direzione Y. (Se massimo grado in Y≥2, entrambi i gradi devono coincidere perché F è lineare in Y.) Allora il coefficiente Y² allinea i due fattori fermi. Scrivo, in ordine ciclico dopo rotazione,

```
f=(p₁(Y+M₁+A), p₂(Y+M₁−A), r ℓ),
g=(q₁(Y+M₂+B), q₂(Y+M₂−B), s ℓ),
```

con le forme maiuscole in X,Z. H(Y,Y)=0 dà Π=Γ₁p₁p₂=−Γ₂q₁q₂≠0; il coefficiente Y² forza r=s. Ora il coefficiente Y del cubico è `2Πr ℓ(M₁−M₂)=K X Z`. Somma delle due righe raw in Y, a scala 3: `2Π(M₁−M₂)+r[Γ₁(p₁+p₂)+Γ₂(q₁+q₂)]ℓ`. L'ultimo termine è zero per bilancio. Dunque M₁−M₂=DX con D≠0, e normalizzo ℓ=Z conservando r. Si ha `K=2ΠrD`.

La parte di F a Y=0 deve annullarsi, dunque `DX(M₁+M₂)=(A−B)(A+B)`. Se `A−B∥X`, le due righe in Y impongono Γ₁p_i+Γ₂q_i=0 per i=1,2 confrontando Z. Questo è incompatibile con Π+Γ₂q₁q₂=0 e λ≠−1. Pertanto `A+B=C X`, e pongo `A−B=V=F X+E Z`, E≠0 (altrimenti il caso appena escluso), con `M₁+M₂=(C/D)V`.

Definisci `P_i=Γ₁p_i`, `Q_i=Γ₂q_i`; bilancio su Y dà somma totale zero. Il coefficiente Z nel bilancio pesato delle sei forme, tenendo conto che `(M₁+M₂)/2` è comune e le due forme ferme sommano 2rZ, fornisce

`(P₁−P₂−Q₁+Q₂) E/2 + 2r=0`,

cioè `(P₁+Q₂)E=−2r`.

## Grandezze fisiche e contraddizione

Dalle due righe di H in Y (gli addendi nelle forme ferme sono lungo Z, non X),

```
H_YX=Π(D−F)/3,   H_XY=Π(D+F)/3,
d=H_XY−H_YX=2ΠF/3,   H_XY+H_YX=2ΠD/3.
```

L'alternante raw `τ` è (1/3) somma dei det delle due triple pesati; espandendo la riga ferma in Z dà `τ=(Πr/3)[(C+F)−(C−F)]=2ΠrF/3=r d`.

Nella coordinata Z le due forme mobili f hanno valori (C/D+1)E/2,(C/D−1)E/2, in g inversi. Il contributo dei loro prodotti diretti in H_ZZ si cancella per i pesi Π,−Π. Il resto è

```
H_ZZ = (r E/6)[(C/D+1)(P₁+Q₂)+(C/D−1)(P₂+Q₁)]
      = (r E/3)(P₁+Q₂) = −2r²/3.
```

Applica C739: `3dτ=K(H_XY+H_YX)` impone F²=D², mentre `2K²=9d² H_ZZ` impone F²=−3D². Con D≠0, incompatibile. Questa chiusura non usa la carta generica C734, né richiede che gli altri coefficienti raw siano nonzero. Restano massimo grado in Y pari a 1, oppure 3 (tutti sei attivi sull'asse). Nessuna conclusione globale rank22.
