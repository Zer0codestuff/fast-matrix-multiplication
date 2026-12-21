# Batched integer shielding for near-optimal tapes

This strengthens the [integer/rational quadratic-gap proof](PROOF.md). It changes only the fast ballast's cost. The new cost is O(n² M+M⁴) instead of O(n² M²), for M=max(2,w+30s). In particular the full quadratic saving gap on near-optimal Q or Z tapes now allows both packet width and peak allowance to grow as n^delta up to delta=1/4. The exponent condition is delta≤min(omega_R−2,omega_R/4). The previously proved order n² caps on polynomial-size tapes are unchanged.

Start with the same overwriting of two reserves, S1 and S2, with dimensions M and 2M+1. The three telescoping error tensors are thin in their respective featured directions. Expand each thin leg in its coordinate basis, so each remaining problem is a matrix on the two opposite legs at a fixed featured coordinate h.

Split that matrix into its four rectangles according to inside or outside S2 on each opposite leg.

* On the outside/outside rectangle, expand into at most n² coordinate rows. The resulting product anchors have both opposite factors supported outside S2 and the same featured factor e_h. Batch these anchors into groups of at most M.
* On rectangles with one inside leg, expand in the inside coordinate units. On the inside/inside rectangle expand in both coordinate bases. The total number of these anchors per featured slice is at most 2|S2|+|S2|². Apply the old single-anchor integer stencil to them.

Consider an outside/outside group of b≤M original anchors. Place them at native parameter values x=0,…,b−1. Interpolate each of its three literal factors coordinatewise using the Newton basis binom(x,k). The coefficients are integer forward differences when the anchors are integral, so every value at any integer x is integral. Rational anchors give rational values. Polynomial interpolation is linear, so the two opposite factors remain outside S2 for every x. The featured factor is always e_h. In all three legs add the same feature

    J( Z_b(x) · (1, U+x, …, (U+x)^(M−1)) ),
    Z_b(x)=product_{j=0}^{b−1}(x−j),

at the S2 coordinates. Here J is the previous length-2M+1 polynomial evaluation shield, and U is a distinct address range of this group. At the native points the perturbation is zero. At nonnative points it is a nonzero scalar times the standard global Vandermonde vector before J.

The product polynomial has degree at most D=3(b+M−1). Use D+1 consecutive nonnative nodes starting at x=b. Each exterior native evaluation can be expressed using the nonnative evaluations with integer coefficients: expand about b in the integer-valued Newton basis and use finite differences at b,…,b+D. For every given nonnative node the Lagrange coefficient has a fixed nonzero sign at all x<b, so summing those expressions for x=0,…,b−1 leaves a nonzero integer weight at each selected node. Thus the entire group is reproduced in O(b+M) new products, at polynomial bit cost. This is a single compiler for the whole group, not once per member.

For any output product of an outside/outside group, its unperturbed S2 offset in the featured leg is zero or one-sparse and in the other two it is zero. For the unbatched groups each offset is one-sparse by construction. Therefore the same global small-subset independence proof works: the aggregate of the live feature vectors is nonzero at ≤M distinct global interpolation nodes, J gives Hamming weight ≥M+2, and the literal offsets affect at most M positions. Use globally disjoint integer address ranges for all groups of both kinds. The old main ballast still vanishes on S2 and has independent S1 features.

There are O(M) featured coordinate slices in the three errors. In each, the outside/outside groups use O((n²/M+1)M)=O(n²+M) terms, and the single-anchor groups use O((M+M²)M)=O(M³). The resulting O(n²M+M⁴) overhead is O(n^omega_R) whenever delta≤min(omega_R−2,omega_R/4). At equality there is no assertion of a subleading overhead; a constant-factor cost is compatible with n^(omega_R+o(1)). The rest of the approximate reconfiguration proof uses only M-independence and the exact sum and is unaffected. In particular omega_Q=9/4 and omega_Z≥omega_Q give the stated uniform 1/4 cap, with omega_Z=9/4 known independently as cited in the main proof. This is not an upper bound on unrestricted tensor rank.
