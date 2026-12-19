# Over characteristic zero a 312 scheme must replace at least eight original products

Fix the A255 ternary 313-product algorithm. Every sum of at most seven selected original rank-one tensors has tensor rank equal to its size over every characteristic-zero field. Thus a 312 scheme, even with arbitrary complex coefficients, can retain at most 305 of the original terms. This strengthens the unrestricted-field six-product cutoff, independently of the [nine-changed-parities result](EIGHT.md) for odd-localized algorithms. Neither result bounds unrestricted matrix multiplication rank.

## Complete circuit inventory

The two-mode incidence criterion and union argument are in [README.md](README.md). Extend the signed census through seven labels without assuming a binary coloop persists over Q. For a minimal rational dependence S of primitive integral projective representatives, some binary circuit C lies inside S. If C stays dependent then S=C. Otherwise contract the independent C by ordinary rational elimination. In the quotient, the remaining elements of S form a circuit. A zero quotient vector gives a singleton; proportional nonzero quotient vectors give all two-circuits.

For larger remaining sets, clear common factors and choose an integral primitive representative of each quotient direction. A rational circuit in this new list again contains a binary circuit. Recurse on the quotient list with budget reduced by |C|, then expand repeated directions and test each original seed deletion by exact integer elimination. The budget drops by at least two at every recursion. Multiplying an intermediate row by a nonzero scalar does not change its projective dependence. The argument works over Q; all these dependence tests agree with every characteristic-zero extension because they use only rational matrices.

The three modes have 135,329, 53,303 and 64,015 signed seven-circuits. The completed incidence enumeration leaves 1,783 subsets through size seven. Integer minors coming from binary exterior-power maps settle all but two. One is the previously certified six-term two-path tensor. The other is a seven-term tensor with an ordinary 2×2 matrix-product restriction.

## The exceptional seven terms contain Strassen

In source order (49,116,195,255,263,264,269), map the original three families of factors linearly to Strassen's products (M2,M4,M7,M3,M1,M5,M6) in that order. On each original slot the destination vectors are the indicated Strassen vectors times these signs:

    first:   −  +  −  −  +  −  +
    second:  −  −  −  −  +  +  +
    output:  +  −  +  +  +  −  +

The three signs multiply to +1 on every slot. The verifier uses exact rational row reduction to check that each relation among the original seven vectors in each mode becomes a relation among the proposed destinations. This is precisely the condition that each linear map is well-defined on the factor span. Extend arbitrarily on a vector-space complement. The image is the 2×2 multiplication tensor, checked directly on all 64 coefficients. Its bilinear rank is seven by Winograd's classical theorem, equivalently by the Alder–Strassen bound 2 dim(A)−1 for the simple algebra A=M₂. Linear restriction never increases tensor rank. Thus the original seven-term fragment has rank at least seven. This use of the classical 2×2 lower bound is the only external mathematical input needed at this step.

## Replay

From this directory compile the C++17 helpers join.cpp and sevenjoin.cpp as described in [SEVEN.md](SEVEN.md). Then run:

    python3 -B signed_fixture.py
    python3 -B rational7.py > seven-signed.json
    python3 -B finish.py
    python3 -B strassen_witness.py

The independent signed fixture compares every candidate against direct rational Gaussian elimination on two overlapping source subsets. Results: [signed circuit census](seven-signed.json), [fixture](signed-fixture.json), [exceptional Strassen projection](seven-strassen.json). Earlier statements at radius six remain correct but are no longer the strongest characteristic-zero conclusion.
