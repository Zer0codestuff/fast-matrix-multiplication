# Three-slice binary tensor rank complexity

The paper proves NP-completeness of ordinary binary tensor rank with exactly
three linearly independent square slices, including a unit slice, two
complementary half-rank projections among the seven contractions and five
nonsingular contractions. It is a decision theorem for unrestricted actual
binary rank, not a field-extension, border-rank or approximation result.

Exact verification:

```sh
python3 -B verify.py > /tmp/three-slice-binary-replay.json
diff -u replay.json /tmp/three-slice-binary-replay.json
shasum -a256 -c SHA256SUMS
```

The small exact replay uses complete rank-additive splitting enumeration and
literal binary SAT gadget matrices and CP tapes. The negative large fixtures
use the proved whole-module rigidity followed by exact module-choice
enumeration, not exhaustive search over all possible large CP tapes.
