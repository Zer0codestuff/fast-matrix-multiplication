# C829 · Chiusa completamente la carta I (due cicli accoppiati) dell'ala singolare raw4

Contesto C827/C828, ripetizione mista sul grande P e cubo Q puro, dim M(R+X)=4, x₀ in X raw spento. Solo carta I di C708 (i due slot del supporto accoppiati, g₁(x₀)=g₂(x₀)≠0, g₃(x₀)=0); non la carta II. Su ℂ e dualmente per Y.

## Dati trasferiti da C708/C710 (solo passi lineari)

V=R+X, U=M(V)≅V/Cx₀ l'iperpiano raw in E (5D). I due cicli collassano a cyc(β⊗β⊗h), con slice P uguale a κ₀β², κ₀≠0; le due gambe del terzo sono a,b. Tutte le forme collassate scendono al quoziente; sui tripli in V le Q-active muoiono. I passi 1–2 di C710 usano solo che x₀ è raw spento, non la forma delle eccezioni: β|R è la normale nonzero al Borel che preserva x₀, con norma duale zero per il Gram della traccia su sl₂.

Poiché Ω|U≠0 (dim isotropa max3), Ω|U∝a∧b. N=rad(Ω|U)=ker(a,b). Si hanno F|U∈β²U*+abU* e G=H_P+κ₀β²+a⊗b, Gram fisico simmetrico rango 3. Ogni nonzero z∈N∩ker β è singolare e soddisfa C827. N contiene la direzione e di f=g; se z non proporzionale a e, N=⟨e,z⟩.

## U=ker v

Con v|U=0, H_P coinvolge solo u,w e Ω|U ha supporto ⟨u,w⟩, quindi a,b stanno in questo piano. Per rango 3, G=G_uw+κ₀β² ha G_uw nondegenere 2D e β indipendente, con l'asse β ortogonale. Pertanto β annulla il radicale fisico X/Cx₀ e ha norma duale 1/κ₀≠0 sul quoziente R. Contraddice la normale isotropa del Borel. Include z∥e perché Q_e∝dv.

## v(z)≠0

p=f+g,q=f−g, e scala z a v(z)=1. C827 dà p(z)=0, q(z)=2τ, uw=(1−t²)/4, t=2δτ, δ²=−3. La riga Hessiana F''_z(e,·) è nonzero e proporzionale a p, quindi β∥p: per F∈β²U*+abU*, z annulla a,b,β e e annulla a,b; la riga deve essere lungo β. Nel quoziente β=0 scrivi
v'=Z, u'=uZ+S, w'=wZ+T, q'=qZ+2δ(uT−wS).
Il cubico ristretto è Z Q(S,T)+2(S³+T³). a,b dipendono solo da S,T perché annullano N. Pertanto Q=A S²+B ST+C T² è multiplo dello stesso ab che divide S³+T³. Qui
A=(3/2)(1+3t)u, B=(3/2)(3t²−1), C=(3/2)(1−3t)w.
Q nonzero: se B=0 allora t²=1/3, uw≠0 e A,C nonzero. Un divisore quadratico del cubico binario con tre radici distinte ha AC=B², B³=−C³. Usando w³=−(1−t)²(1+t)/8 si ottengono
−3+14t²−27t⁴,
8(3t²−1)³−(1−3t)³(1−t)²(1+t).
Il resto del secondo sul primo è 16t(t−1)²; il primo non si annulla a 0 o 1. Contraddizione che include u=w=0.

## v(z)=0, U≠ker v

z non è proporzionale a e; se u=w=0 la normale Ω_z sarebbe ancora dv, escluso. Da C827 uw=3τ²≠0. La riga Hessiana F''_z(e,·) è proporzionale a p(z) dv. Inoltre β(e)≠0 poiché e non singolare su U (Q_e è dv). Una riga nonzero imporrebbe β∥v, che annulla e, perciò p(z)=0. Scala τ=1; il vincolo rimanente dà q(z)=2 oppure −6 e u³=−3δ, w=3/u. In coordinate su U scrivi
u'=uZ, w'=wZ+b₀v, b₀=−q/(2δu), q'=qZ+s, p'=β+ℓ(v,s).
ℓ lineare perché β(e)≠0, β(z)=0, con scala di β a coefficiente 1 lungo p. a,b dipendono solo da v,s. Dopo divisione per v, il coefficiente di Z di F|_{β=0}/v è −3q(s−Lv)/2 con L=(6wb₀²+3ub₀)/(3q/2). Quindi ab è a scala v(s−Lv). Il coefficiente lineare in β di F è 3vℓ/2, da cui ℓ∥s−Lv (incluso zero). Necessariamente
C₂|_{s=Lv}= v²[2b₀³−1/4−3L²/4]=0 .
Il verificatore trova −4/27 per q=2, e zero per q=−6. Resta solo q=−6, L=δ, ub₀=−δ.

### Contraddizione finale dei due alternanti

Poni s'=s−δv. ℓ∥s' e ab∥vs'. La diagonale di H vale −2u'w'+v²/2+p'v. Quindi G sul sottospazio s'=0, in coordinate Z,v,β, ha righe
(-6, δ, 0), (δ, 1/2, 1/2), (0, 1/2, κ₀).
Il determinante è 3/2 indipendente da κ₀; il sottospazio proietta isomorficamente su R=sl₂. La vera alternanza T(z₁,z₂,z₃)−T(z₂,z₁,z₃)=tr([z₁,z₂]z₃) deve avere quadrato −2 det G=−3. Ma il pezzo accoppiato è simmetrico, e l'alternante del terzo ha fattore a∧b∝dv∧ds', quindi non contribuiscono. Quello della tripla è multiplo di dv∧du'∧dw'=0. Resta l'alternante della binaria f∧v∧g (coefficiente ciclo esattamente 1), con f=(β−6Z+δv)/2, g=(β+6Z−δv)/2. Ha valore −3, quadrato **9**, non −3. Contraddizione.

Riproduzione in fmm_mixed_P_singular_4d_typeI.py e C-FMM-829-mixed-P-singular-4d-typeI.log. Nessuna soluzione rank22 o chiusura di tutte le ali ancora.
