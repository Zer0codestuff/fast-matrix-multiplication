# D10 — Independent C17 triangle audit

Only the corrected factors are exact. `audit_C17_exact.json` retains
failed old SHA evidence; never mistake that file for the six fixed
artifacts. `audit_C17_local_result.json` independently compares
the corrected rational tensors with each previously fully verified
input, canonicalizes primitive factors and exact weights, strips
unchanged terms, and checks every coefficient of each 5→4 local delta.
All six corrected outputs preserve the tensor. The first corrected
format was also replayed in full with a second implementation:
12,845,056 equations, zero defects, SHA
5f51d48414e118a937e048bbd0c10ce530bc8cac0bdaffe8908ba05d703f0264.

| shape | corrected rank | previous local rank | external Q/Z closure cap64 | external saving |
|---|---:|---:|---:|---:|
| 14×16×16 | 2,098 | 2,099 | 2,110 | 12 |
| 16×18×18 | 2,876 | 2,877 | 2,891 | 15 |
| 17×20×20 | 3,753 | 3,754 | 3,771 | 18 |
| 18×20×20 | 3,822 | 3,823 | 3,838 | 16 |
| 19×22×22 | 4,876 | 4,877 | 4,894 | 18 |
| 20×22×22 | 4,952 | 4,953 | 4,970 | 18 |

Both Q/Z and permissive comparisons agree. The new effect is six saved
products across six formats atop the 55 previously checked local schemes,
not the full 97 products compared with the external-only reference.
A proposed exact family \(R(2d)-16d-2\) would improve the benchmark
at even N=16,18,20,22; at N≤14, existing alternatives remain smaller.
That family continues hypothetically to improve the scoped rank comparison
by one over the local two-cut formula where it is best: do not infer its
universal validity from the four explicit sizes checked here. Extended
numbers are in `audit_C17_scope_result.json`.

The move's algebra is an exact composition of familiar common-leg
changes of basis and rank elimination: normalize the two double
classes, generate their same-B connection, use the A-line relation
to inject the candidate into the third class, then reduce that class.
The useful novelty is the three-class selection rule, exact certificates,
and transfer across these examples, not a proof of a new primitive
permitted move or a global rank lower bound.

## All 26 direct replicas and composition

The stable release comprises 26 corrected direct algorithms. A second
lightweight raw FMMQ1 parser checked each changed tensor exactly: 26
comparisons, 511,969 touched sparse coordinates, zero residual entries,
and exactly 5→4 per input. It checked the source and output against
their independently established SHA-256 digests. The complete result is
`audit_C17_delta_all26_result.json`. The latter supersedes the original
six-example delta report.

The exposed C++ closure algorithm separately reproduced all 70 rows of
the original cap32 derivation CSV (26 direct and 44 derived, all −1).
Rereading explicitly Q/Z-labeled primary source indexes gives exactly
the same 70 at cap32. At cap64 in the expanded Q/Z snapshot, the 26 seeds
also decrease bounds on 1,225 derived formats (maximal saving 15), or
1,221 if the four finite E witnesses have already been admitted. These
are consequences of split/crop/product closure, not extra algebraic
search results; only 4 affected formats overlap across these scenarios.
See `audit_C17_all_closure_result.json`.

A line-by-line inspection also certifies the parametric family
\(R(2d)-16d-2\) for \(d\ge4\) from the pinned five relevant live boundary
terms, so that statement no longer needs to be hypothetical. The
hypothetical wording in the earlier quantitative paragraph only concerns
testing formula values in isolation from the algebraic proof. In
particular, no estimate supersedes the actual best count for each size
regardless of what construction gives it.
