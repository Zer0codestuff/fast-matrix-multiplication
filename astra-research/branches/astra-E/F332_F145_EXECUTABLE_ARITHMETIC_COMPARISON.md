# F145: executable exact rational arithmetic compilation (F319–F327)

## Scope and fixed product circuit
We keep the already Brent-verified F145 exact 12×96×82 Q construction: 33 groups, 17 leaves of shape 6×24×12 in 1,029 products, 10 of 6×24×11 in 950, and 6 of 6×24×36 in 2,960. Total 44,753. The exact F145 original matched comparator 44,981 has a specified two-width class; this ledger does not change or strengthen that rank comparison, and no global rank, exponent, experimental time, or novelty of ordinary CSE is asserted.

Each of the three global forward maps takes physical coefficients in one matrix and returns one linear form per scalar product. A/B are direct; C is evaluated by exact adjoint. The physical stencils independently precompose the leaves. For the directed 6×24×12 leaf the native group source is 6×12×24, and the 1↔2 input permutation induces both physical transposition of the assigned coefficient spaces and an interchange of factor modes. The arithmetic code handles this orientation explicitly. For the 2,960-product leaf the order is Smirnov40 outer term first and oriented Orly74 inner term second; changing order of its two linear Kronecker passes does not permute product labels.

## Why the circuit transformations preserve the tensor
A DAG node is either one rational scale or one signed addition; signs are aliases. Exact identities implement zero, signed cancellation, commutativity of linear addition, doubling as one addition, and gate hash-consing. F321’s residue fingerprint has no probabilistic correctness role: every alias candidate is independently expanded as a sparse vector over Q before replacement, so a collision never changes the map. F322 groups and schedules outer/interface/leaf partial sums to reuse an already materialized signed pair without changing coefficients. F323 additionally searches complete and all-but-one subsums, always checking exact rational equality. No identity permutes two scalar factors in a bilinear product.

If a forward C map has n roots, m outputs, a binary additions and s unary scales, first prune unreachable vertices. Assuming all physical roots appear, the reverse pass receives 2a+s+m contributions distributed across n+a+s nodes. Accumulating each nonempty list requires (2a+s+m)−(n+a+s)=a+m−n additions. The number of scales conserves s. This count includes repeated output aliases. It is an upper bound: a separately compiled reverse circuit can combine contributions before accumulation.

F327 constructs that separate reverse circuit, with 44,753 distinct product variables as roots. Each reversed edge carries the original signed coefficient. Equal magnitudes in an accumulation can be kept as one pending scalar; signed sums and their exact rational equalities are reused. The pending coefficient is materialized only when differently weighted node values must be combined or when a physical output is emitted. This further changes the gate ledger without changing the linear result of the reverse C map.

## Verified ledger at 04:01 CET
Same F145 exact factors (stock1 reproduces the improved F300 Orly74 chart):

| Method | Products | Add/sub | Nonunit scales |
|--|--:|--:|--:|
| F312 compositional per-leaf ledger | 44,753 | 487,128 | 24,132 |
| F319 whole-DAG structural reuse, original within-row ordering | 44,753 | 469,344 | 24,092 |
| F322 exact gate-cover scheduling | 44,753 | 449,115 | 23,892 |
| F323 exact whole/partial reuse | 44,753 | 448,374 | 23,892 |
| F323 plus materialized weighted C adjoint F327 | 44,753 | 448,374 | 22,566 |

The final ledger uses the A/B DAGs from F323 and the actual reverse C DAG from F327 `deferred`. F320 reproduces the three leaf tensors with all 32,368,896 elementary Brent equations and nine auxiliary block tests (all zero). It independently evaluates the global DAGs over sparse Q vectors and matches every factory/stencil row: 44,753 per leg, with 2,644,248 A, 7,349,848 B, and 2,366,538 C nonzero coefficients; equality includes all implicit zeros. F327's separate transpose replayer verifies all 984 output forms against the independently collected transposed forward map, including the same 2,366,538 nonzero coefficients.

F330 atlas tests every projective common factor of this compiled rank witness (prime fingerprints only partition candidates; exact comparisons and modular rank lower witnesses finish them). A and B have no repeated projective factors; C has exactly 150 groups of size two with independent other-side maps. These results rule out fixed-factor local pair/group compression of this specific compiled witness only.

Artifacts: `F323-F145-GLOBAL-SIGNED-DAG-stock1.json{,.gz}`, `F320-F323-F145-GLOBAL-SIGNED-DAG-INDEPENDENT-EXACT-stock1.json`, `F327-F323-actual-C-adjoint-deferred-stock1.json.gz`, `F327-F323-C-ADJOINT-EXACT-deferred-stock1.json`, `F330-F323-GLOBAL-COMMON-FACTOR-RECOMPRESSION-stock1.json`. All saved locally, no publishing.

## 04:13 CET verified refinement (F333, newer stock2)

The final local portfolio is now **444,399 add/sub +17,362 nonunit scales**, at the same rank 44,753. Relative to the earlier F323+F327 implementation it saves 3,975 additions and 5,204 scales. Two changes: (i) F317 deeper Orly74 gauge now 417+2 in actual (2,8,6) orientation, versus 455+10 at matched 3,000-seed original; six exact 2,960 leaves inherit that choice; (ii) F313 policy0 phases optimize virtual-channel scales in the ten 950 leaves with identical coefficient rows. F320 confirms the full circuit against the previous ordinary mathematical leaf/stencil sources where applicable, including all 134,259 exact factors and 2,300,548 nonzero C coefficients for the new stock. F327's separately compiled literal adjoint matches all 984 output forms. Verified artifact `F320-F333-F145-GLOBAL-SIGNED-DAG-INDEPENDENT-EXACT-stock2.json` plus `F327-F333-C-ADJOINT-EXACT-deferred-stock2.json`.
