# F223 — A direct embedding of the 27 zero packet in ordinary 4×4 MM

The 27-term intrinsic witness in F222 embeds, together with its exposing dual, into the three 16-dimensional physical factors of ordinary MM4 over F₂. Attach it to the 64 usual coordinate products. The resulting explicit 91-product fixed binary chart is exact and has no lift preserving all factor residues modulo 2 to the same target modulo 4. This is a demonstration of the zero-packet obstruction inside a compact ordinary format, **not** a rank upper bound of interest, a global MM4 lower bound, or a claim that the 91-term tape cannot be replaced/recompressed. In particular smaller nonliftable MM4 charts can exist independently.

View physical factors as coordinates A[i,j], B[j,k], C[k,i], row-major from zero. The three injective embedding maps, in the order of the F222 intrinsic chart, are

    A: [0,8,4,2,1,10,9]
    B: [0,14,13,12]
    C: [4,11,9,13,5,15,7].

They are found by requiring that for every nonzero dual coefficient its A/B pair have unequal j labels, its B/C pair unequal k labels, and its C/A pair unequal i labels. Hence varying one factor of any classical coordinate product never encounters a nonzero dual coefficient; these inequalities protect all coordinate-product tangents immediately. The packet itself is binary zero under the embedding and preserves odd carry pairing since the embedding has no coordinate aggregation. No arithmetic differential argument uses characteristic zero.

Independent direct coordinate replay checks all 4096 target coefficients and 4368 termwise derivative pairings (all exactly zero modulo two), and the half-carry of tape minus exact ordinary target pairs oddly with the embedded dual. By Gaussian lift duality the fixed residues have no mod-4 lift. The two executable files and explicit ordered factors are `recursive-poison/zero_packet_27_embed_small_mm{,_check}.py` and `recursive-poison/zero_packet_27_embed_small_mm_result.json`. The n=3 solver result was negative for this literal coordinate-design model only, not for arbitrary embeddings or any tensor-rank claim.
