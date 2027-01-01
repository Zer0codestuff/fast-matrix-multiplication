# Independent review and interpretation

**Assessment: 8/10, pure combinatorial topology.** A sharp asymptotic upper bound in every even dimension solves the unrestricted extremal question and gives a negative answer to the four-dimensional Question 6.9 of Spreer–Tobin. It does not settle their stronger manifold-only Conjecture 5.1, the loopless question, or the exact finite optimum. No algorithm or measured computation gain is claimed.

For connected abstract pairings of ridges of n d-simplices with d even, including self-pairings, the number v of corner-equivalence classes satisfies d v ≤ (d−1)n + d(d+1) + 2. Thus the asymptotic supremum of v/n is (d−1)/d, with the lower construction credited to prior work. There is also the stated loopless inequality and a nonnegative exact deficit identity for every connected-prefix ordering.

## Mathematical gate

The independent inspection of Sections 1–4 passed. Every corner of a specified label lies in d ridges, and each ridge pairing internal to a facet collection contributes the same multiplicity twice. Since d is even, the total label multiplicity crossing any cut is even. Each non-root facet has a prior gluing and therefore may introduce at most one label. If one is introduced it is unique on that facet, and the sole ridge omitting it is the sole backward gluing. Every forward non-loop incidence at that facet carries this label once. For any connected component of the later facets adjacent to the introducing facet, all earlier facets omit the label and no edge connects different later components. The label parity forces an even positive count of forward arcs into this component. Thus t_i ≤ q_i/2 at introducing facets and t_i ≤ q_i otherwise.

When nodes are adjoined in reverse, the component count changes by 1−t_i; its telescoping identity is sum t_i=n−1. Pairing all ridges gives total forward incidences (d+1)n/2−L_G−L_B, and introducing facets contribute d−2ℓ_i. Substitution yields dG=(d−1)n+2−2L_B−2S and hence the exact identity for v=k+G. These counts handle disconnected suffixes, multiedges and loops, and require no validity assumptions above the corner labels. The additional backward count also checks.

The direct latest [Spreer–Tobin arXiv:2401.11152v2](https://arxiv.org/html/2401.11152v2) (1 July 2026), Theorem 6.4 and Proposition 6.6, give the sharp unrestricted lower family. Question 6.9 explicitly asks whether a four-dimensional (pseudo)manifold family can exceed 3/4. The present universal upper rules this out even for arbitrary identifications; the paper's stated experimental validity of the full canonical pseudomanifold family is not promoted into a proven claim. Current exact-target primary searches disclosed no equal upper bound. The loopless Question 6.10 and stronger main manifold Conjecture 5.1 remain open here.

## Exact replay

Frozen original manifest 5ff27df27950e52424d4f06dbb71ee813884124220ce3775b75f8610bea4e47f. All SHA and independent default Python replay compared byte-identically. The recorded check/visit counts sum to 7,260,476, including 72 literal fixtures, 50,000 lower arithmetic controls, and aggregate integer ledger checks. These are counts of recorded checks/visits, not millions of distinct topological specimens. No solver or topological manifold classifier was used. The original source bytes are unchanged.
