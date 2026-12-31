# Independent release review

**Conservative importance: 8/10.** This is a complete counterexample to the minimizer half of Zhao's 2017 Conjecture 9.6 for every regular degree at least three, with the same finite induced-forbidden constraints for every positive fugacity. It is an exact static combinatorial theorem, not an algorithm, numerical result, or measured hardware improvement. The forbidden family is deliberately broad; there is no assertion about only forbidding cycles, about the supremum, or about efficient optimization.

Author source manifest: `b2989a910e58fb367f95f918693582aa789624320efcb436b6353337465078c3`. All original files and the original checksum manifest are copied literally. This review is separate from the author's source.

## Independent proof gate

* The deleted core forest has exactly d−2 edges and lost degrees equal to the sum of the two attachment indicators. The two ports are interchangeable. Joining copies cyclically restores every deficient degree, including a ring with two blocks.
* Finite radius-six neighborhoods enforce ordinary unrooted induced-forbidden constraints: an interior vertex already has all d incident edges, so induction by distance makes any forbidden induced copy an actual full ball at its specified root. For d≥4 triangular-edge components identify the blocks; the separate cubic diamond-and-port argument covers d=3. The radius is sufficient to check all relevant incident edges and triangle witnesses. Thus every permitted component is a ring of at least two blocks, while all sufficiently long rings are permitted.
* The core has independent-set polynomial u=1+(d+1)λ+(d−2)λ² because the deleted graph is a forest. Selecting one port leaves three mutually adjacent core vertices, giving v=λ(1+3λ). Adjacent forbidden cyclic events cannot coexist; disjoint events factor. Literal inclusion-exclusion and the scalar coefficient identity yield a^k+b^k, with a>b>0 for λ>0. Normalized values of every finite ring are strictly larger than a^(1/(d+3)), converge to it on long rings, and remain strictly larger under disjoint unions. This proves nonattainment over the complete permitted class, not only over a selected family of examples.

## Direct primary comparison

[Y. Zhao, Extremal regular graphs: independent sets and graph homomorphisms](https://arxiv.org/pdf/1610.09210), p. 17, Conjecture 9.6; [journal version](https://yufeizhao.com/research/extremal-regular-graphs.pdf), p. 842: arbitrary finite induced-forbidden families, not just forbidden cycles. [Sah–Sawhney–Stoner–Zhao, JCTB 138 (2019)](https://doi.org/10.1016/j.jctb.2019.01.007) concerns unconstrained graph degree extremizers; [Cambie–Jooken, arXiv:2311.05542v2](https://arxiv.org/abs/2311.05542v2) concerns particular occupancy-fraction extremizer conjectures. Current targeted primary searches through 2026-12-31 found no equal-scope result. This literature gate does not assert exhaustive priority.

## Independent exact replay

All four source file hashes and the source manifest hash independently matched. On the Mac, with the default Python interpreter:

```bash
shasum -a 256 -c SHA256SUMS
set -o pipefail
python3 -B verify.py | cmp - evidence.json
```

Both commands exited zero; verifier output was byte-identical across independent replay. 1,257,769 recorded exact controls include 838,278 literal independent subsets, 18 actual full ring coefficient lists, 139,403 neighborhood-offset guards, 931 actual rooted neighborhoods, 126,939 interior-degree guards, 2,090 block and outgoing-edge controls each, 51,205 actual ring degrees, 74,322 cyclic event subsets, and 2,850 scalar root-power identities. These are finite reproducibility checks, not a substitute for the complete all-parameter proof.
