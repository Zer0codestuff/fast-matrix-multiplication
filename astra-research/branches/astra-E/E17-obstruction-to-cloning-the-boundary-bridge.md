# E17: C17 cannot compress the same five-term packet at any other vertex

After the five E11 cuts, for each vertex i take exactly the five boundary terms with offsets `(0,14,16,15,23)` in the pinned even LITA boundary template. The C17 identity compresses this packet from five to four at fixed vertex f2. Can one transplant that savings to an entire orbit of ordinary vertices? For this exact packet the answer is no: **the first-factor flattening has rank five** at every other fixed or ordinary vertex, for every integer d≥13. This is a local obstruction to any rank-four replacement of this packet alone, not a lower bound for the complete multiplication tensor or a larger regrouping. At f2 the flattening rank is four and the C17 replacement is optimal for the isolated packet.

For each of f0,f1,f2,f3,f4,L and a representative ordinary vertex v0, form the three coefficient maps with the five source terms as columns. Their rows are indexed by matrix-coordinate equality types. First compute a basis of row evaluations in each factor by exact arithmetic in Q(m). The rows of the two-factor paired map are spanned by the pairwise elementwise products of the two row bases; this is just bilinearity of entrywise multiplication. Exact elimination gives the following ranks:

| Vertex | Factor coefficient ranks A,B,C | Paired B⊗C rank | A flattening rank |
|---|---:|---:|---:|
| f0 | 5,4,3 | 5 | 5 |
| f1 | 5,4,4 | 5 | 5 |
| f2 | 4,4,2 | 5 | 4 |
| f3 | 5,4,2 | 5 | 5 |
| f4 | 5,4,4 | 5 | 5 |
| L | 5,4,4 | 5 | 5 |
| v0 | 5,4,4 | 5 | 5 |

Because the paired map is surjective onto the five term coordinates, composing with the first-factor map gives a flattening of rank exactly the rank of the first factor map. For each rank-five case, selected genuine coefficient rows give the pivots of two 5×5 witnesses. `boundary-bridge-flattening-roots.json` records that none of the pivot numerators/denominators have an integer root in m≥7. All pivot coordinates have realizations throughout this range. Thus each lower bound survives specialization, rather than holding merely at a generic m. Within the E11-equivariant construction, the ordinary-v0 obstruction transports to every ordinary vertex.

The closest false lead was f3: four of the five C17 row identities hold exactly, but the needed identity among A factors fails already at coefficient (A0,A0), with residual `−2m−8`. A different rank-four replacement of the *same* packet is nevertheless impossible by the flattening proof. Look instead for a different packet, wider exchanges or other shared factors. A separate exact primitive normalization scout found no more elementary duplicate-pair merges in the final finite d19 A0 or d27 A2 witnesses after E16.

Core reproducer `boundary_bridge_flattening_scout.py`; raw pivots in `boundary-bridge-flattening-scout.json`, integer-pole program below in `verify_boundary_bridge_roots.py`. No external writes.
