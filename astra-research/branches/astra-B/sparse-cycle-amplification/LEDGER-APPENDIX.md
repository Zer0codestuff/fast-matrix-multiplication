# Hermitian dual-bank exact product ledger

Fix the same literal q³ outputs y=ax+b, allowing arbitrary entries
throughout both input arrays and omitting only unrequested outputs.
The middle/contracted dimension is 2. There are q² central outputs
and q(q-1)/2 ordered unordered-slope representatives, each lifting
over q intercepts to a path. Thus (q²(q−1)/2) paths cover every
noncentral output, precisely two per path.

| Gates billed | Exact count for fixed numeric order | Explanation |
|---|---:|---|
| Private products | (3q²(q−1)/2) | Three per path, no assumption of further reuse |
| Central products | (2q²) | One pair for each central edge, including those with no associated path |
| Terminal products | (2qsum_a |{N(a-c):c>a}|) | One distinct H0,H1 pair per a,b,d |
| Residual outputs | 0 | All central and noncentral incidences covered |

The distance sum is at most ((q-1)(r-1)) because no d is zero,
all d are in F_r and the last slope contributes 0. No correction
is double-priced as a private or center gate in this ledger; gate
reuse is permitted even if a multiplication has been charged in
more than one family numerically by coincidence, but we do not
take extra savings for such coincidences. Each output's coefficients
are 0 or ±1. The setup of the label schedule is separate; storage of
the quotient schedule is O(q²), and writing or executing the full
schedule is O(q³) operations. We count data-ring products, not total
operations or timing. More additions relative to classical dot
products are possible and expected.

For width k even, apply the construction independently to k/2
channel-pairs; for odd k there is an additional single channel
with q³ ordinary products. The q=3^(2m) pinned isolated-cycle
benchmark uses (2q³-(q³-q²)/6), same literal edge mask, same type
of rank upper bound. The exact asymptotic ratio is (3/2)/(11/6)=9/11.
Neither construction is claimed optimal. In the literal disjoint
biclique-cover model the benchmark is 2q³ by C4-freeness and rank
of singleton-shore rectangles; the comparison in this table is with
the stronger cycle-packing portfolio, not only that weaker model.

Run:
    PYTHONDONTWRITEBYTECODE=1 python3 replay_hermitian_dual_banks.py

    q      new exact counts   pinned exact counts    difference
    9                 1386                  1350           −36
    81              893754                975402         81648
    729          607850406             710359470     102509064

q=81: center banks 6561, terminal banks 46656, and private path count
262440. All 531441 physical outputs and each matching certificate
identity are even evaluated on noncommutative M_2(Z) inputs.
q=729: replay checks all 531441 quotient incidences before lift; no
claim of expanding or numerically evaluating the 387420489 physical
outputs. q=9 is a negative control for the finite-size comparison.
