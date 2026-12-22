# F210 — Independent audit of C892 §1 only

Positive. No missing mixed lanes, accidental coefficient ±2, ordering issue, or duplicate charge per output. Geometric subgroup packing, entropy, novelty, and priority were not part of this audit.

For one fixed output i, let J_l be the other positions agreeing with it at argument l, and let X_l,Y_l be their A/B lane-l sums. Each position belongs to at most one J_l: two distinct affine functions over a field cannot agree at two distinct arguments. Write X=Σ_l X_l, Y=Σ_l Y_l. Expanding in the free ordered A→B symbols and subtracting the private product leaves the desired diagonal and exactly these errors:

    Σ_l (A[i,l] Y_l + X_l B[i,l])
      − A[i,w] Y + X B[i,w] − Σ_{l≠h} X_l Y_h.

In particular, same-lane neighbor×neighbor terms cancel algebraically, whether their physical diagonal indices agree or not. Each surviving mixed neighbor×neighbor term uses two disjoint J sets and hence a genuine physical cross-pair. In the first three summands, exactly one vertex is the target i; the A/B-side and explicit lane w distinguish the families. Disjoint J sets and distinct rows/columns therefore prevent either a repeated occurrence inside a family or two families creating the same variable pair. All coefficients are −1, 0, or +1. There is never a ring-data factor from bank B on the left. The label field's characteristic has no bearing on the identity in the data ring.

The actual bank address is (physical row, physical column, row lane, column lane), not a position, RS codeword, axis value, group index, or output offset. A different matching can therefore reuse even if its assignment of codewords differs, and even when that cross-pair is itself the desired output of another matching. The bank takes raw operands in every case. The global unique desired-output assignment means there is no second contribution to a fixed output from another matching. The w² per physical pair is a safe upper bound; the w,w key is in fact never needed by this tape, which does not affect the asymptotics. Per matching the counted private products are k plus (w−1)m pooled within that matching, separate from the cross bank charge.

Independent code `audit-B-shared-path/replay_affine_lane_tape_C892.py`:

* Six pairs (m,w)=(2,2),(2,3),(3,4),(4,5),(5,5),(8,9), constructing extension-field arithmetic directly where used. Coefficients in a free ordered A/B monomial model, through 240,704 raw local coefficient contributions, checker detects every mixed-lane term and exact sign.
* A dense 16-side fixture with 256 distinct outputs, varying the subgroup by offset and independently shuffling affine-word assignments per matching: 2,560 correction applications for just 1,400 physical bank keys; 756 keys repeated, up to 8 uses. Every bank coordinate is also a desired output. Exact M₂(Z) data replay passed all 256 outputs. Deliberately dropping all mixed-lane corrections or reversing bank arguments fails at every output.

Do not infer that the small fixture beats a comparator. Nothing from this check asserts any full-square improvement.
