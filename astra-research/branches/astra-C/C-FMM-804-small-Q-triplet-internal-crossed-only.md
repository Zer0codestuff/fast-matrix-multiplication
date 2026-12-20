# C804 · Tripla raw3 interna: le rette sono necessariamente incrociate e il raw interno è nilpotente

Contesto C766/C797, le due P-only hanno basi su R0=ker n e tutte a,b delle P-only annullano h=x₀,k=y₀. **Anche le loro g annullano h,k.** Infatti T(h,r,s)=T(k,r,s)=0 per r,s∈R0. Raw P è cieco a h,k; raw Q sparisce per r,s; le Q ordinarie hanno entrambe le gambe a,b cieche su R0 e non contribuiscono. Nelle P-only sopravvive esclusivamente Σ a_i(r)b_i(s)g_i(h/k). Le due dyadi su R0 sono indipendenti (a_i e b_i ne sono basi), perciò g_i(h)=g_i(k)=0.

> Lo stesso controllo è necessario in C765/C791 prima di dire che le P-only muoiono sulla frontiera x=h oppure y=k. Nel caso raw Q esterno si usa R al posto di R0 e le **tre** P-only sono basi su R, dando la stessa proof di g_i(h)=g_i(k)=0. Ciò chiude la possibile lacuna di rotazione in C765/C792, non cambia le loro conclusioni.

Poni Z=span(P,R0), dimensione 3 nella copia fisica Mat₂. Per ogni z∈Z e d∈D, l'ordine
`T(z,h,d)=tr(z h d)=Σ_Q g_i(z) a_i(h)b_i(d)`
non ha contributi P-only (h annulla tutte e tre le gambe), raw P (h cieco), raw Q (z cieco), né le altre rotazioni Q (a_i(z)=b_i(z)=0). È un covettore puro Y in B_Q. Per C766 il supporto B_Q ristretto a R+Y è span(b puro Y,c con parte interna nonzero), quindi B_Q∩Y*=C b. La mappa z↦zh su Z ha rango al più 1. Dualmente dall'ordine con k il rango di z↦kz è al più 1.

I kernel totali di z↦zh e z↦kz in Mat₂ sono due piani distinti. Ognuno deve essere **contenuto in Z**: intersezione con Z di dimensione ≥2 e kernel totale dimensione2. La loro somma dimensione3 coincide con l'iperpiano {z:kzh=0}, dunque con Z. Ma P=I∈Z ⇒ kh=0. Sono esclusi tutti i casi accoppiati. Scegli h=e₁, k=e₂* nel Mat₂: R0 è esattamente il piano superiore {r₂₁=0} di sl₂, quindi il duale di traccia di n è proporzionale alla matrice nilpotente E₁₂.

**Conclusione:** la tripla raw3 interna Q resta soltanto nel ramo incrociato a covariante interna nilpotente. La binaria affine non è toccata. Non un lower bound rank22 globale.
