# The entire native D1069 scalar physical orbit is integral exactly at exceptional units

Let O be **any integral domain** with fraction field K. For a legal scalar D1069 triple t0,t1,t2∈K (t0,t2≠0,1 and t1≠0), apply arbitrary physical gauges in GL4(K)^3 to its pinned native 48-term formula. There is such a gauge with every whole atom integral over O **if and only if** t0, t0−1, t1, t2 and t2−1 are all units of O. This classifies the entire scalar three-parameter physical-orbit family, not just its odd chart or formal residue neighborhoods.

In particular no legal rational parameter and arbitrary rational physical gauge of this family gives division-free integer48 over Z, and no Q₂ physical gauge at any legal Q₂ parameters gives 2-integral48. The result also applies over any domain admitting a residue field F₂. It is not a global rank lower: genuinely nonphysical refactorings, other rank-48 algorithms, and evaluating the source at noncentral matrix companions are not addressed. Exceptional units do exist in some other domains, including the Eisenstein integers already treated independently by D1034.

## Eight explicit balanced two-atom certificates

Use zero-based source slots. Let P_(a,i) be the cyclic product of the three native physical matrices of slot i beginning at vertex a: ABC, BCA, or CAB. Whole-atom integrality implies P_(a,i) is entrywise integral by contraction. Under a physical gauge it conjugates by G_a. Therefore all scalars tr(P_(a,i) P_(a,j)) are invariant under physical gauges and are integral whenever the gauged whole atoms are integral; this does not require each factor separately to have been normalized integrally. Exact coefficient-level polynomial arithmetic gives:

| Vertex | Pair of slots | Invariant |
|:--:|:--:|:--|
| 0 | 7,2 | t0 |
| 0 | 9,0 | −1/t0 |
| 0 | 32,4 | t0/(t0−1) |
| 1 | 4,2 | −t1 |
| 1 | 14,3 | 1/t1 |
| 2 | 5,1 | −t2 |
| 2 | 6,0 | −1/t2 |
| 2 | 32,2 | −1/(t2−1) |

The third invariant minus 1 is 1/(t0−1). Thus integrality forces each parameter and each inverted allowed denominator to be an element of O with inverse in O. Conversely, if precisely these allowed denominators are O-units, every displayed native coefficient is integral, so no gauge is needed. This is characteristic-free because these are signed integer polynomial identities, not interpolation or numerical comparisons. In particular a candidate with a parameter having a pole at 2 is ruled out just as directly as an odd parameter violating the gap criterion. The contractions even recover the three parameters on the labeled family; they are stronger than a singleton trace or normalization test.

Replay `python3 -B f446-replay/verify_F460_D1069_integral_orbit_iff_exceptional_units.py`, output pin 44ed30545690e542fd5b480d9f55b5dab3d6cbd60471c51ec89e07358aadeb9f. It rechecks all eight signed identities by multiplication of sparse integer polynomials and clearing exactly the six native factors; source pin 312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7. The public starting points [Dumas–Pernet–Sedoglavic 2603.18699v3](https://arxiv.org/abs/2603.18699v3) and [Li–Wang–Hu 2607.15069v2](https://arxiv.org/abs/2607.15069v2) concern related rational algorithms and parameterized isotropy; the theorem here is only about the fixed native D1069 scalar physical family. F458's residue-boundary search over 27 charts motivated the identities but is not needed for this proof.
