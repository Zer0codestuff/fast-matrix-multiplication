# Famiglia parametrica di algoritmi rettangolari su Q
18 dicembre 2026. Risultato verificato indipendentemente; tutto locale.

Per ogni intero d≥13 esiste una decomposizione esatta per ⟨2d−5,2d,2d⟩ con al più R_LITA(2d)−39d−11 prodotti, dove R_LITA(n)=(n³+9n²+17n+12)/3 indica il conteggio della costruzione quadrata di partenza, non il rango ottimo. Il certificato usa cinque restrizioni oblique e la simmetria delle etichette: due blocchi fissi 14×14 e 2×2 per stadio, invertibili nella gamma, e 284 orbite distinte di termini eliminati (245+39(d−6) prodotti). Verifica indipendente delle 46.628 voci simboliche. Il teorema non è un'estrapolazione da esempi.

Quattro decomposizioni concrete eliminano sette prodotti ulteriori, non inclusi nel teorema:

| Formato | Confronto Q/Z | Nostro schema su Q | Risparmio |
| --- | ---: | ---: | ---: |
| 29×34×34 | 16.286 | 16.085 | 201 |
| 31×36×36 | 19.207 | 18.928 | 279 |
| 33×38×38 | 22.537 | 22.083 | 454 |
| 35×40×40 | 25.977 | 25.566 | 411 |

Confronto: chiusura per composizione e ritaglio sui cataloghi Q/Z confrontati e sulle ricette preesistenti di fmm, dimensioni intermedie fino a 64, escludendo border rank e modelli commutativi. Non prova un primato assoluto, né un primato a ogni dimensione; altre costruzioni battono la formula in alcune taglie. Il controllo esatto indipendente dei quattro schemi verifica 8.144.682.656 coefficienti senza violazioni.

- [Prova parametrica E11](branches/astra-E/E11-symbolic-five-cut-proof.md)
- [Quadro sperimentale E09–E10](branches/astra-E/E09-E10-transport-results.md)
- [Audit simbolico D](branches/astra-D/audit_E_symbolic_result.json)
- [Confronto indipendente dei primi tre](branches/astra-D/audit_E_closure_result.json) e [del quarto](branches/astra-D/audit_E_d20_closure_result.json)
- [Verifica esatta dei primi tre schemi](branches/astra-D/audit_E128_result.json) e [del quarto](branches/astra-D/audit_E128_d20_result.json)

La significatività rispetto a Wells/Paradigma sta nella portata parametrica e nelle quattro costruzioni che superano il confronto verificato. Non migliora il 313 di Wells, non ha la stessa restrizione d'anello e non cambia l'esponente asintotico.
