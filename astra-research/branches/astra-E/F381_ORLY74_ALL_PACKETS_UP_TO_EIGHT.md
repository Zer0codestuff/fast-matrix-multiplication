# The pinned Orly rank-74 chart has no compression confined to ≤8 products

Scope: a subset of k original products is kept as a tensor, with all other
74−k original products exactly unchanged. For 1≤k≤8 such a packet has tensor
rank exactly k over any characteristic-zero field extension of Q. This
does not exclude replacing nine products, a coupled change of more terms,
or rank73 for the complete 2×6×8 tensor. The source is
`2x6x8_m74_Q_F135-Orly.txt.gz`; exact initial verifier F135, and F314
independence of each of the three complementary dyad sets. All three of
those pair maps are also full rank modulo 251 (directly rechecked by F374).

### Complete census without scanning fifteen billion full tensors
The prior F334 closes k≤6. For k=7,8 encode a support selection as a
74-bit mask and each B coordinate as its incidence mask. The search
enumerates every B-factor linear matroid circuit modulo 251 of size ≤8,
with counts for sizes3,4,5,6,7,8 equal to 2,12,8,16,20,18 (and none for 1,2).
Start from each smallest index i. In a partially chosen set, if a
coordinate currently occurs exactly once then any dependent extension
whose relation includes every term must use another term hitting that
coordinate. Branch on every such term from the least-branching row.
If no coordinate is singleton, branch on every unchosen permissible
index. Stop on dependencies: a bigger dependent set is unnecessary for
the census of minimal dependencies. Any true circuit has independent
proper subsets and nonzero coefficients at all its indices; starting
from its smallest element, there is always a branch that follows it.
Duplicates in the same seed are removed only by equality of the exact
support bitmask. Every reported circuit is itself minimal by rank checks
after deleting each index.

Any packet with rank less than k has no leg independent over Q, since
its complementary product dyads are independent. If a leg is independent
modulo 251 it is independent over Q. Hence all candidates contain one of
these B circuits. Enumerate all k-element supersets of every circuit,
reject C-independent ones by an incremental exact modular pivot basis,
deduplicate remaining bitmasks, then reject A-independent ones. Candidate
counts are recorded in F370. No reliance on heuristic sampled circuit
search or finite-field tensor-rank lifting.

### Exact rational coloop peel
If original term `a⊗b⊗c` is a coloop in two legs of a packet, say a and b,
then its rank is additive with the remaining packet. In a hypothetical
smaller decomposition, take the a-isolating slice and swap/subtract one
product to remove its a coordinate (the substitution lemma). The
remaining tensor differs from the original remaining packet by a tensor
whose b factor is b. A projection annihilating b and fixing all
remaining b factors removes this difference, so the remaining packet
uses at least one fewer product than the initial hypothetical total.

The coloop property is certified on the **rational matrices**, not
inferred from a single prime. Let r be the full leg rank restricted to the
packet modulo 251. After deleting the term, certify that its leg matrix
has rank <r modulo 251,257,263. The integer source has squared factor
column norms ≤46 (raw maxima 46,35,8 in the three legs). Any minor of
size ≤8 has square at most 46⁸, smaller than (251·257·263)². Thus all
r-minors after deletion vanish exactly by divisibility and Hadamard, while
the full leg contains a nonzero rational r-minor visible modulo 251.
So each indicated coloop and substitution is rationally valid. Repeat
until the core has ≤6 slots, or no further peel is available.

### Residuals and reproducibility
The remaining distinct cores are all closed by ordinary flattenings,
Strassen commutator rank or exterior Koszul minors. These are polynomial
matrix rank certificates. Modulo a prime a nonzero minor remains nonzero
over Q, and their characteristic-zero tensor-rank implications therefore
apply to the original projected core. They are not appeals to modular
tensor rank as a black box.

| Size | Total packets | B and C deficient mod251 | All 3 deficient | Exact peel to ≤6 | Distinct remaining cores |
|---|---:|---:|---:|---:|---:|
| 7 | 1,799,579,064 | 390,056 | 62,452 | 62,388 | 64 (40 Koszul +24 commutator) |
| 8 | 15,071,474,661 | 7,767,645 | 1,905,572 | 1,900,791 | 701 (579 Koszul +82 commutator +40 flattening) |

Run `F369_circuit_support_branch.run <F369-ORLY74-MOD251-CIRCUIT-INPUT-leg1.txt`
to generate the B-circuit table (compile the correspondingly named .cpp
with clang++ -O3 -std=c++17). The full B-first census is
`F370_circuit_union_packets.run <F370-ORLY74-PACKETS-{7,8}-CIRCUIT-INPUT.txt`.
The supplied inputs encode zero optional C-circuits, so the executable
uses the C incremental rank test, not the discontinued standalone
C-circuit enumeration. The output is F370-ORLY74-PACKETS-{7,8}-CIRCUIT-CRT.json.
Then `F374_orly74_circuit_packet_residuals.py` takes the relevant F370 JSON,
the exact original gz and packet size as its three arguments. Its JSON
has zero pending core in both sizes.
