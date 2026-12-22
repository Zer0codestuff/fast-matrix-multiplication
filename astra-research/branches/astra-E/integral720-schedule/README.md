# Exact arithmetic schedules for ordinary 8×12×12 multiplication

This is an evaluation audit of a **fixed** bilinear tape, not a new rank result.  
Inputs are row-major 8×12 and 12×12; output is row-major 8×12. Each listed product is one scalar A-side times B-side product in that order. Every other operation is one binary addition or subtraction; copy, wire fanout, and literal zero carry no arithmetic cost. There are no negation aliases in the executable, divisions, or nontrivial constant multiplications.

| Exact integer-coefficient tape | Products | A add/sub | B add/sub | Output add/sub | Total add/sub |
|---|---:|---:|---:|---:|---:|
| D1071, optimized fixed formula | **720** | 1,362 | 2,514 | 2,262 | **6,138** |
| [Perminov's exact 735-product coefficients](https://github.com/dronperminov/FastMatrixMultiplication/blob/master/schemes/results/ZT/8x12x12_m735_ZT.json), recompiled | 735 | 875 | 1,083 | 1,526 | 3,484 |
| Matched integral composition: [Cenk–Hasan §4](https://doi.org/10.1016/j.jsc.2016.07.004) 4×4/49 × the same 2×3×3/15 inner leaf used in D1071 | 735 | 791 | 1,113 | 1,460 | **3,364** |

These are measured circuit counts, not proven optima. D1071 saves 15 products but costs 2,774 additional add/sub operations against the strongest tested 735-product control. It becomes cheaper in the uniform weighted arithmetic model only if a product costs strictly more than 2,774/15 ≈ 184.93 add/sub units; equal-weight totals are 6,858 vs 4,099. No claim about runtime or a best global decomposition. The [Lille 720 catalogue entry](https://fmm.univ-lille.fr/8x12x12.html) independently lists the ordinary Kronecker rank upper bound. Its catalogue coefficient family should not be identified with the termwise integral D1071 being evaluated here.

## Improvements on the fixed 720 tape

Ablation counts are physical (all signs accounted for, same 720 products) and are replayed in `ablation-receipt.json`.

| Compiler | Add/sub |
|---|---:|
| Flat signed/coefficient-ratio pair CSE, forward and transpose | 13,751 |
| 48 native slots, 15 products per slot, local integer bases | 7,252 |
| Plus a projective difference forest | 6,491 |
| Also move common denominators into selected local decoders | 6,293 |
| Two-parent signed output expressions on the transposed A/B preparation maps | **6,138** |

The factorization in `build.py` reconstructs each native leg as `Q_t W_t`, where `W_t` takes the physical entries to the 6, 9, or 6 slot coordinates and `Q_t` produces the 15 per-term forms. It compares all 2,160 rows of the reconstructed factor matrices against the D1071 artifact before searching. A local integral shear is the identity `Q_t W_t = (Q_t S_t^{-1})(S_t W_t)`: use only generators of determinant one, hence no division in execution. On the C leg the forward covector circuit is finally transposed.

For every slot and leg, all occupied polynomial blocks have the same Laurent denominator tuple. The companions and their shifts by the identity have integer inverses, independently checked by multiplication. Thus any portion of the denominator can move into the tiny decoder: with its common action denoted `D_t`, factor `Q_t D_t W'_t` as `(Q_t D_t) W'_t`. The good C circuit moves the whole denominator; it is **not** a division performed on data.

The difference forest reuses whole forms after cancellation: instead of computing a row independently or extracting identical unsigned pairs, use `u = ±v + h` with a sparse signed difference `h`. The two-parent refinement permits `u = ±v ±w + h` for two earlier forms. A residual may cancel arbitrary coordinates of its parents, and all residuals are synthesized together. Cost heuristics only decide which candidate to try; each actual DAG is checked over Z and counted. Direct polynomial block banks and globally shared physical input shears were also tried and did not improve the final circuit.

## Independent verification and use

`replay.py` is standard-library-only and does not import the compilers. It expands the three emitted DAGs, verifies equality of each of the 720 D1071 factors and the 735 Perminov factors up to compensating signs, then checks **all 1,327,104 ordered integer coefficients** of each executable against ordinary matrix multiplication. It also checks 12 dense noncommutative `M_2(Z)` fixtures per schedule, and on the two pinned tapes rejects a deliberate factor deletion. The Cenk–Hasan control has its own full coefficient check; it is a separate construction, not a factorwise match to Perminov. This preserves functional correctness over arbitrary associative rings with the same ordered interpretation. Use:

```sh
python3 replay.py
```

The evaluator is `replay.evaluate(A, B, json.loads(tape), zero=..., add=..., sub=..., mul=...)`. It reads 96 and 144 entries and returns 96. This is a fixed tape without any hidden precomputation on the inputs. The checker expects the pinned D1071 file (read-only) in the sibling branch D and includes the author-published Perminov JSON locally. The strongest 735-product challenger uses the previously verified Cenk–Hasan implementation kept in `../ordinary-mm8/`.

To reproduce the search from the sources, use Python 3 plus NumPy, and a C++20 compiler:

```sh
c++ -O3 -std=c++20 shared_pairs.cpp -o shared_pairs.run
python3 build.py 720 735
python3 structure.py 720 --only basis
python3 structure.py 735 --only basis
python3 laurent.py
python3 physical_basis.py  # search/control; did not improve the final result
python3 affine_forest.py
python3 freeze.py 720 735
python3 ch_control.py
python3 replay.py
```

The denominator and coefficient-source files are pinned in the compiler/receipt:
- D1071 SHA-256 `43cc600e36ef305dfede5d8daa7f83b1210f3ef8663d180ced8039da79afd7eb`.
- D1069 outer Laurent source SHA-256 `312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7`.
- Perminov author data SHA-256 `5dd453dee5a113a0637dcbe1428ab0b61b5a205acdbe5462f9971585bad398b0`; its raw W is the transpose of ordinary output order.
- Final `executable-720.json` SHA-256 `bbf440f955254bcb2a62be8c79dde987d5c2a5f4c2e0ea025378a12599b38bce`.
- `replay-receipt.json` SHA-256 `1175356fa7f4d0df081af029c305c9f6ff9963c9d976c6aabd29bb8703b77e3b`.
