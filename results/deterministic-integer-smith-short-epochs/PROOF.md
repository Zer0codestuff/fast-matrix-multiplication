# Short epochs for deterministic integer Smith form

Research draft, 26 December 2026. This is a proposed proof, pending independent review. All logs are binary and brackets mean reduction modulo integers.

## 1. Claim and sources

For an integer matrix A of order n >= 1 let H = max(1,max |Aij|), h = ceil(log(2nH)), N = nh. In deterministic soft O(n^2.832 h) bit operations one can compute

* the signed determinant, including zero on singular inputs,
* for nonsingular inputs, a good odd prime, the entire Smith list (including the largest factor), a reduced Smith massager, and the two quotient maps of the base result,
* under the same external deterministic Hermite reduction as the base result, the nonsingular row and column Hermite forms.

Soft O suppresses polylogarithms in n and h only. There is no assumption on conditioning, factorization, invariant multiplicities or a supplied prime. The exponent is an absolute upper bound using specific available rational bilinear schemes. This is not a claim of a uniform saving for every hypothetical value of omega. The deterministic matrix multiplication target remains open here.

The base result throughout is [the base subcubic proof](../deterministic-subcubic-integer-smith-and-hermite/PROOF.md) at revision 37b3147cbb75887fc89a6f1c329c72a9fae6513e, dated 26 December 2026. Its bound at tau = 2.372 is soft O(n^2.872 h). Its algebraic reductions are retained, with revised dimensions and proofs of the new cost bounds below. A search on 26 December located the following relevant primary sources. This search does not certify priority.

* [Birmpilis, Labahn and Storjohann, v2, 21 September 2022](https://arxiv.org/abs/2111.09949v2), [JSC 116, 2023](https://doi.org/10.1016/j.jsc.2022.09.002), give Las Vegas Smith form with multipliers at expected soft O(n^omega h) bits, hence the largest factor as well. Their Corollary 60 also charges the size of the full scaled fractional inverse. See also their [ISSAC 2019 deterministic solve](https://doi.org/10.1145/3326229.3326263) and [ISSAC 2020 massagers](https://cs.uwaterloo.ca/~glabahn/Papers/issac-2020.pdf).
* [Labahn and Storjohann, v1, 8 May 2026](https://arxiv.org/abs/2605.07784v1), give Las Vegas square Hermite at soft O(n^omega h) bits. [Section 11](https://arxiv.org/html/2605.07784v1#S11) explicitly raises deterministic largest-factor computation at that scale. We use only their deterministic Hermite reduction for the final corollary.
* [Reuter, v1, 22 August 2026](https://arxiv.org/abs/2608.21932v1), gives deterministic determinant at soft O(n^omega(1,1,2) h) bits, with the exponent for n by n times n by n².
* [Jianwei Li, Hexagon 2612.07964v1, 25 December 2026](https://hexagonmath.org/2612.07964v1), [Sections 3.1 to 3.5](https://hexagonmath.org/pdf/2612.07964v1), claims deterministic inverse and signed determinant at soft O(n³ h) bits for nonsingular integers. Its fractional inverse yields the largest factor by lcm. Its bounded lift, centered corrections, row queries, and bordering are relevant antecedents. Hexagon's number is local to that service. We do not assume Li's main theorems.

The innovation here is to reuse a bounded inverse for a short run of adaptive quotients. A failed column is paired with a test of the **whole dual row**. A long row itself pays for a large removal. Otherwise the row gives exact integer corrections to all columns in the active batch. Only a few rows need explicit verification. A separate online rounding rule keeps the permanent presentation short across all such runs. Finally independent full solves are packed into a wide multiplication.

## 2. Arithmetic conventions and schedules

Use the following powers, rounding sizes up. Below, exponents in cost tables omit the common factor h.

    a = .46       b = .54       c = .08 = b-a      g = .62 = b+c
    T = ceil(n^a) h             D = ceil(n^b) h
    k = ceil(n^b)               l = ceil(n^c)

Remove only cyclic groups of order > 2^T. A removal of order > 2^D is called large. There are at most n^b removals and at most n^a large ones, by Hadamard. Each epoch works on at most k columns and ends after at most l ordinary removals or one large removal, whichever comes first. The exact leaf rule appears in Section 6.

**Matrix multiplication.** Use [Vassilevska Williams, Xu, Xu and Zhou, v2, 4 November 2023, Table 1](https://arxiv.org/pdf/2307.07970v2#page=3), with slack, over Q. Use tau = 2.372 for squares and 2.795, 3.251 for n by n times n by n^1.5, n by n² respectively. Convex interpolation gives an exponent at most

    .92 (2.795) + .08 (3.251) = 2.83148

for width n^1.54. Indeed tensor fixed bilinear algorithms at scales n^.92 and n^.08, rounding each scale up to a power of its fixed base. The strict slack allows fixed exact ranks (equivalently use the asymptotic rank characterization, with interpolation of fixed degenerations). Recursion including the linear combinations costs the same up to logs since ranks dominate the flattening dimensions. At each depth clear fixed rational denominators by common scaling, dividing out the accumulated powers at the end. On w-bit representatives this adds O(log n) bits and works even over composite moduli by lifting to Z first. For width n^z, 0 <= z <= 1, just tile into squares of side n^z at exponent 2+(tau-2)z. Transposition permits either side. Splitting a matrix of long integers into h-bit digits across columns or rows when the other operand is short is exact, with balanced recombination linear up to logs in the digit volume. Throughout, "short" permits soft O(h) bits. Extra polylogarithmic widths can be processed in separate blocks.

**Other primitives.** Use standard deterministic quasi-linear integer multiplication, division, extended gcd and stopped extended Euclid. For rational reconstruction with bounds A0,B0 and modulus P > 2 A0 B0, test the convergent for the residue divided by P with last denominator <= B0, checking bounds, unit denominator and congruence. Indeed for a reduced solution p/q one has yq-jP=p and |y/P-j/q| < 1/(2q²), hence a convergent. Its next denominator exceeds P/A0-q > B0 by the consecutive-convergent error bound, unless exact. Column or row lcms are stopped at the bound. For support splits at modulus m, gcd(m,t^ceil(log m)) extracts the full prime part supported on t using modular powering, with m=1 handled separately.

Use [Storjohann, ETH dissertation 13922, distributed PDF, Lemma 7.14 and Corollary 7.15](https://cs.uwaterloo.ca/~astorjoh/diss2up.pdf#page=68) for modular Smith with invertible transforms over Z/q at soft O(s^tau log(2q)) bits for order s. Gcdex uses extended gcd and unit lifting, setting the lift to one on the complementary prime support. For Stab(a,b,c) divide a,b,z=gcd(q,c) by their joint gcd and take the coefficient of the new b equal to one on the full support of the new a in the new z and zero elsewhere. The resulting combination is a unit modulo the new z. No factoring is used. Retain the rectangular consequences of base Section 2. For m by s, m >= s, compress blocks of s rows in a binary tree by padded square Smith, undoing the column operations, dropping zero rows and tracking the active row selectors. This costs soft O(m s^(tau-1) log(2q)), including the s by s right transform. Transposition gives wide compression. Solving L C = R modulo q given ker C contained in ker R and at most s target rows has the same cost by dividing the transformed columns by the Smith pivots. These arguments use the ordinary Smith structure theorem. Modulus one requires no arithmetic.

## 3. Permanent presentation and online balancing

For nonsingular B write G(B) = [B^(-1) Z^m], of size |det B|. A label denotes a right side. If [v/d] has order d, choose u reduced modulo d with uv = -1 mod d by balanced extended gcd. An arbitrary integral shift of v/d is allowed. Set

    Z = [ I   v/d         ]        Z^-1 = [ I+vu   -v ]
        [ u   (1+uv)/d    ]               [ -du     d ]
    B+ = diag(B,1) Z.

This is integral and det B+ = det B / d. Old fractional columns map by x -> ((I+vu)x,-du x) modulo one. The new label maps to zero. The map is onto, kills [v/d], and by sizes has precisely that cyclic kernel. Label orders always decrease by divisibility. When deleting independent cyclic factors from a modular Smith basis, process decreasing orders. The negatives of the corresponding left rows pair to -1/d and zero on later factors. Reducing modulo d preserves these pairings since later orders divide d. Extend future rows and columns by zeros. Integer shifts do not change the calculation.

The naive growth estimate for r such updates charges order r² extra bits summed over row bounds. Here r can exceed sqrt(n). The following online choice of the integer shifts prevents this. With d_i the removed orders and w_i the first n coordinates of u_i, define

    B_r = [ A                   0 ] R^-1
          [ W = stack(w_i)      J ]
    R unit upper triangular with leading I_n,
    J lower triangular with diagonal 1/d_i.

Indeed appending x=v/d to the old variables appends -x above the diagonal in R. Multiplying B+ on the right by the enlarged R gives the new row (u R_old, 1/d), so the entries of J in that row before the diagonal are precisely the entries of u R_old on earlier added columns. It suffices to bound both R and R^-1 by 2^O(log²(2n)).

Here is an explicit construction. Use a binary interval tree of power-of-two size m between 2n and 4n (the initial n columns are fixed). Work with a dyadic approximation R0, rounding each new prescribed residue -v_i/d to a multiple of 2^-p before selecting integer shifts. Let p = 100 ceil(log(2m))². For each dyadic split into left and right intervals with current upper triangular blocks

    [ L   C ]
    [ 0   F ],

require |C F^-1|_max <= 1/2. This only constrains new columns. To append a column in the right interval, first finalize its part above the diagonal inside that interval by recursion. If this part is z and the former right block was F, the new column of C F_new^-1 is c - C F^-1 z. Choose the integer shifts of c by nearest integer rounding to satisfy the requirement. Recurse only into the left interval if the new index is there. Empty blocks cause no difficulty. The initial identity satisfies all splits.

At each split C = (C F^-1) F and the inverse cross block is -L^-1(C F^-1). Thus by induction both max norms are <= m^ceil(log m) for every prefix. Use exactly the same shifts on the true residues. The row sum norm of the perturbation is <= m 2^-p, so the geometric series bounds the true inverse row sum by twice the approximate inverse row sum. This proves the claimed bit bounds. The choice is inexpensive. Compute F^-1 z by back substitution, then multiply by C. There are only O(r) added indices, the initial columns being an identity. Dyadic denominators require O((r+1)p) bits since each triangular path touches at most r added indices. Intermediate sums have this bit bound up to logs by the same norm estimates on subintervals (or the elementary path expansion). Each insertion costs soft O(n(r+1)²+n log(2d)) bits, using O(n(r+1)) nonzero scalar operations per level. This does not require the exact inverse of R.

Consequently new top columns have soft O(h) bits and bottom row i has O(log d_i + log²(2n)) bits throughout, with total bottom bit bounds soft O(N). Compute Bv/d in the original n by n block by digit splitting, exponent <= 2+.372b for nonlarge removals and tau for large ones. All other scalar arithmetic per removal costs soft O(n(N+r log(2d))) using the length sums, including the divisions and additions. Summed over the run this scalar border arithmetic is soft O(n^(2+b) h), while the online balancing step above sums to soft O(n^(1+3b)) = soft O(n^2.62), both well below the target exponent. All permanent presentations admit the pure bottom-row expansion of base Section 3, using a digit length soft O(h) large enough for total dimension O(n). In detail split each long row into signed digits in radix beta and add variables for Horner tails with unit diagonal auxiliary equations. The auxiliary block is unimodular, the Schur complement is B, and all auxiliary solution coordinates for old right sides are integral combinations of the old ones. Thus projection on permanent variables identifies the fractional groups and preserves their orders. This expansion is used only when rebuilding.

## 4. A fixed lift and its query costs

Assume a good odd prime p of O(h) bits for A. It remains good for every presentation. At the start of an epoch expand the current B to a short U of order m = O(n). Choose h0 = ceil(log(2m max(1,||U||_max))) and X the smallest power of p >= 2^(4h0). The double-plus-one lift of base Section 3, originating in [Pauderis and Storjohann, ISSAC 2012, §3 and Corollary 6](https://cs.uwaterloo.ca/~astorjoh/issac12unicert.pdf) and used in Birmpilis et al. and Li, is

    D1 = centered inverse mod X,     R1 = (I-U D1)/X,
    Cj = centered(D1 Rj² mod X),
    R_(2j+1) = (Rj²-U Cj)/X,
    D_(2j+1) = Dj(I+X^j Rj) + X^(2j) Cj.

Use deterministic field elimination and Newton doubling for D1. Substitution gives U Dj=I-X^j Rj. Writing H0=max(1,||U||_max), induction gives ||Rj||_max <= mH0 and ||Dj||_max <= X^j since m(mH0)²/X <= mH0/2 and X^(-j-1)+m²H0/X <= 1/2. Store only short matrices and D1. At t=2^i-1 large enough that X^t dominates the cofactor bounds of U, with t=O(n), define

    Y = U^-1 Rt = (U^-1-Dt)/X^t,       |Yij| <= 2.
    UY = Rt,        YU = (I-Dt U)/X^t = S.

S too is integral and short by two-sided inversion modulo X^t. Obtain S from Y mod X by multiplying by U and centering, as |Sij| <= 2mH0 < X/2. All denominators divide |det U|. Thus X^t[Y]=[U^-1] and both maps give the same orders. We need only the short matrices even for S since D1 Rt gives Y modulo X.

Preprocessing costs soft O(n^tau h). A modular application of Y on either side at precision soft O(n^z h) bits is done via Dj Rt at the next lift index covering that precision, extending the lift if needed. The recursion uses its predecessor once. Keep the requested modulus throughout and split digits at each of O(log n) short matrix products. One vector therefore costs exponent 2+.372z for 0 <= z <= 1. A batch of k vectors at precision O(T) costs tau because k T = O(nh). Full rational solves with U^-1 on either side and input bitlength soft O(N) use the same recursion omitting Rt, with soft O(N) bits of precision by Cramer's rule. They cost tau singly, or 2.83148 for O(n^b) independent solves together by Section 2. This last assertion uses width soft O(n^(1+b)), including the output. The same applies to B via embedding and projection.

For a base column of Y with prospective order <= 2^w, reconstruct with numerator bound 2^(w+1) and denominator bound 2^w. Reject if reconstruction or the common denominator bound fails. Check U times the candidate against the corresponding column of Rt. For a row f Y with integral f of bitlength L, use magnitude bound 2m max(1,||f||_max), numerator bound this times 2^w, then verify the candidate times U equals f S. Each test is exact by invertibility, and a rejection proves the order exceeds 2^w. When w,L <= soft O(n^g h), these verifications cost exponent 2+.372g by digit splitting, including f S. Initial and subsequent epoch queries use these same stored matrices.

## 5. Updating a batch without another full lift

Use the expanded U temporarily as the initial working matrix V. Keep the permanent B in parallel. After each removal append the Section 3 border to V as well, choosing v/d with the prescribed shift on permanent coordinates and centered auxiliary coordinates. Use u on permanent variables only. The Schur complement after eliminating the old auxiliary block is exactly the updated permanent B. Indeed the new column restricts after elimination to B v_perm / d, and the new row has zeros in auxiliary positions. That block remains unimodular. Hence projection identifies groups and the lift from a permanent class to auxiliary coordinates is uniquely determined modulo one by the auxiliary equations. To see the projection explicitly, write the old auxiliary equations as L y + K z with K unimodular. After appending a variable w the equations are L y + K z + c w with integral c. Modulo one, z = -K^-1(L y + c w), and eliminating z subtracts the auxiliary part of the appended column exactly. The algorithm below already has the expanded column for every ordinary removal, so no additional lift is needed. A large removal immediately ends the epoch and needs only B.

Let the k or fewer selected labels be J, all original. We implicitly maintain a matrix Y_i, initially Y[:,J]. Its columns satisfy

    [X^t Y_i] = [V^-1 E_J],       V Y_i integral,       ||Y_i||_max <= 2+i.

Here E_J selects the same right sides padded by zero. Every ordinary removal has order d <= 2^D. With Z from Section 3 put

    P = [ I + v u ]
        [ -d u    ],       rho = u Y_i,       z = [rho] in [0,1).
    C = nearest_integer( [ v ; -d ] z ) entrywise,
    Y_(i+1) = [Y_i ; 0] + [v ; -d] z - C.

Semicolons inside matrix displays indicate vertical stacking. This differs from P Y_i by an integer matrix. The bound and label congruence follow. Multiplying by V+ gives exactly

    V+ Y_(i+1) = [ V Y_i ; rho - z ] - V+ C.

This proves integrality. Store only the newest i bottom rows of the integral right side. They update by the displayed formula using only the bottom rows of V+. All of these rows have soft O(D) bits since each epoch has at most l steps and the multiplier from an inserted x is at most 2^O(log²(2n)) times O(n) per step. The first m rows of V have bitlength soft O(h+l) by the same growth estimate starting with U. This is O(T) for sufficiently large n. No coefficient of d is charged to those top rows since their new entries are V(v/d), with v/d bounded by the online shifts.

### 5.1 Low-precision decisions

Store Y_i modulo a power Q of p of O(T) bits. It suffices that

    Q > 2 (2+l) 2^(2T) + 2 (m+l) Htop (2+l) 2^T,

where Htop is any simultaneous bound for the top m rows just derived. For example take max(1,||U||_max) times ((m+l+1) 2^(10 ceil(log(8n))²))^l. Constants for bounded n may instead be handled by the base algorithm. Initialize from the batch query of Section 4. Each update uses exact z and C and modular division by denominators prime to p. For each column reconstruct a candidate bounded by 2+l with common denominator q <= 2^T, using the corresponding numerator bound. Check the newest i bottom rows exactly against their stored integer right sides. This suffices. For each top row, q times the difference of its two products (candidate minus true) is an integer because the true product is integral. It is zero modulo Q and has magnitude below Q. The bottom rows have already been checked, so invertibility proves equality. Conversely a column of order <= 2^T always passes. No dense product at precision T is made on a retry.

### 5.2 Finding a removable column

If one column fails, let d_old be the product of ordinary orders removed in this epoch so far. The original corresponding column of Y has order dividing the current order times d_old, by the kernel sizes. Test that base column at bound 2^D d_old using Section 4. The log bound is <= (l+1)D. On failure the current order exceeds 2^D. Obtain it and its generator by a full solve on the current permanent presentation and end with a large removal. On success apply the stored maps P modulo the base column denominator to this column, ignoring integer corrections. Use the resulting class directly as a generator. Its order equals the current label order since X^t is a unit on the group. If it exceeds 2^D, remove it and end the epoch. Otherwise it is an ordinary candidate.

If all columns pass, take the lcm of their orders in sequence. If it stays <= 2^T the leaf is complete. At the first crossing the prefix lcm q is <= 2^(2T) <= 2^D for sufficiently large n. Modular Smith on its common numerators gives a generator of order q, because the exponent of the subgroup is this lcm. This gives another ordinary candidate. In both cases an ordinary candidate has known expanded coordinates. Select u by Section 3 on the permanent projection, which has the very same order.

### 5.3 The row test and the correction

Before committing an ordinary candidate, pull u back through the epoch maps, obtaining f = u P_(i-1) ... P_0. Its entries have soft O((i+1)D) bits. Test the order of f Y over **all** m columns at bound 2^D, by Section 4. In particular this is a row computation on the short base matrix even if the current matrix is longer.

This order equals the order of u V^-1 modulo integers. The extra columns added during the epoch give integral inverse columns, and the earlier columns transform by the P maps. The scalar X^t is invertible on the fractional group. In turn, the order equals that of the restricted permanent row u_perm B^-1, since projection is an isomorphism and u is zero on auxiliary coordinates. If the test fails, discard the candidate. A full left solve on the current B gives this row. Over its common denominator e > 2^D its numerators together with e have gcd one. A balanced extended gcd tree gives a label combination pairing to 1/e. Solve on the right with these coefficients reduced modulo e. The resulting generator has order at least e. Make this large removal and end the epoch. All full solves here use one fresh expansion of current B and have soft O(N)-bit input and output lengths.

On success we know f Y exactly. Recover rho over the selected labels using the integer corrections

    Y_(j+1) = P_j Y_j - L_j,      L_j = C_j + [v_j ; -d_j] (rho_j - z_j).

During the backward row sweep subtract the current row times L_j for each j from f Y[:,J]. Store L_j at its creation. This recovers rho as a rational vector. Since Y_i is bounded, rho has soft O(D) numerator and denominator bits on success. Its denominator divides the tested row order. All L_j entries have soft O(D) bits. Compute z and the new integer correction, append the removal to both matrices and update the batch. The row test prevents unbounded precision in this update. It is essential even when the candidate column has moderate order.

### 5.4 Cost per ordinary attempt

The initial batch has already been charged to the epoch. Each attempt, excluding a possible terminal full solve, costs at most the following exponents. All bounds include the factor h once. The soft signs cover logarithms from the balanced shifts.

| Operation | Exponent before counting attempts |
|---|---:|
| One old column and one pulled-back row test, including verification | 2+.372g = 2.23064 |
| Low reconstruction on m by k and scalar bottom checks, including updates | at most 1+b+c+b = 2.16 |
| Pullbacks and correction products of length O(n) for k labels at l steps, with soft O(n^g h)-bit entries | 1+b+c+g = 2.24 |
| Prefix modular Smith | 1+b(tau-1)+a = 2.20088 |
| New temporary column using short U times a D-bit vector and l additional rows and columns | max(2+.372b,1+c+b) |
| Permanent balancing and border arithmetic for one ordinary step | max(2+.372b,1+2b) = 2.20088 up to logs |

For the last entry n r D costs exponent 1+2b. For the temporary column the original U block is unchanged, and all its other O(n l) entries are short enough for the scalar charge shown. Pullbacks apply P via one dot product and one scalar-vector product, never a dense matrix-vector product. For forward application on a reconstructed column use its common denominator throughout. Products of corrections use integer L_j, avoiding sums of unrelated rational denominators. The entire cost per attempt fits exponent 2.24. Across O(n^b) attempts this is at most 2.78.

## 6. Certification tree and the determinant

Partition the original n labels into consecutive leaves of width k, except possibly the last. On the active leaf start an epoch. Repeat the tests of Section 5 until that leaf is certified, the epoch has l ordinary removals or a large removal occurs. In the latter two cases rebuild from the permanent presentation and restart on the same leaf. There are O(n^a+n^b/l+n^a) = O(n^a) epochs. Every attempt either completes a leaf or makes a removal. Preprocessing, initial batches and large removals including all fresh solves thus fit exponent tau+a = 2.832. Certificates remain valid for previously completed leaves because all later changes are quotients on the same labels.

Use the binary join tree of base Section 5. At a join of children with certificates x,y, the current subgroup of their combined labels is killed by q=lcm(x,y) <= 2^(2T). Rebuild U, and compute the current fractional columns in batches of width k at bit bounds 2T. Use Y on the original labels and multiply by X^t modulo each reconstructed denominator to obtain their permanent classes. Convert to common numerators modulo q and take modular Smith with transforms. Delete all basis factors of order > 2^T in decreasing order as in Section 3, with their paired rows. Record the largest remaining order or one. The deleted direct sum lies in the node's subgroup and is exactly the kernel there, proving the certificate without any disjointness assumption on child subgroups. The root yields M <= 2^T annihilating the final group, since extra labels are integral. The number of nodes is O(n^a), and per level the total number of batches is O(n^a). At each level widths j sum to n, hence the tall Smith costs sum to soft O(n sum_j j^(tau-1) T) <= soft O(n^tau T). For clarity, at joins each reconstructed batch can be verified together by clearing its individual denominators, splitting each column into O(T/h) digits, and multiplying by U in one padded square product. The common numerators and the chosen order generators are obtained by the same tall products as the modular Smith calls. The ordinary border costs were already bounded. Computing X^t modulo the relevant denominators uses modular powering with O(log(nh)) squarings. The determinant magnitude is the product of all deleted orders times the order of the final group. The latter is the product of the modular Smith divisors of B modulo M, since M kills that cokernel. This is a direct determinant algorithm independent of the following reconstruction. Reduction of A modulo the good odd prime resolves its sign.

## 7. Finding a prime and handling singularity

The supplied-prime determinant algorithm is used only on a matrix known to be nonsingular. Sieve the first ceil(n^a) h + 1 odd primes and compute maximum rank n-f and a minor attaining it modulo some p. If A is nonsingular, each tested prime divides its determinant to at least power f by Smith structure. Thus f <= n^b. If this fails, return zero. If f=0, p is good. Otherwise adjoin f unit columns and f unit rows at the complements of the selected rows and columns, with zero corner, to get B0. Its determinant is the selected minor up to sign and p is good for B0. Use the supplied-prime algorithm to obtain its determinant. Compute the bottom f by f block W0 of B0^-1 by a bank of f right solves at exponent 2.83148. Jacobi's complementary-minor identity gives

    det B0 det W0 = det A

also for singular A (equivalently apply Schur complementation to A+tI and specialize the polynomial identity after clearing denominators). Among the first 2(n+f)h+1 odd primes seek one avoiding det B0 where W0 is nonsingular. If A is nonsingular, Hadamard on both determinants guarantees existence. If none exists, return zero. The found prime is good for A by the identity. Hence every later use of the algorithm on A is justified.

The ordinary sieve and prime counting theorem give soft O(u) time for the first u primes. Their lengths are O(log(2nh)) = O(h). Balanced product and remainder trees cost soft O(w+u) for a w-bit integer over this list. Thus the first ranks and reductions cost soft O(n²(h+n^a h)+n^(tau+a) h). The second search uses soft O((1+f²)N+f³ N) including classical field elimination and modular division, of exponent at most 1+3b=2.62. No multiplication of n² entries at full precision is needed.

## 8. Smith list and maps

The algebra is that of base Sections 6 and 8. The cost change that matters is batching independent full solves. For completeness write the permanent final matrix B with upper blocks A,V and the first n columns of B^-1 as the vertical stack E,F. Then M E and M F are integral, and

    [M A^-1] = [C W],       C = A^-1 V,       W = M F.

This follows from A E + V F = I. Obtain C and F by two banks of at most n^b full solves, each at exponent 2.83148. Take q the common denominator of C, a divisor of |det A|. Compress W modulo q to r generating columns, tracking the label combinations. Compute the resulting product with q C, then tall modular Smith. The cost is soft O(n r^(tau-1) N), exponent 2+b(tau-1) = 2.74088, including compression and combinations. The image is M G(A) with orders t_i and generators [M A^-1 v_i]. Trivial images need no work. Independently modular Smith of A modulo M gives the factors a_i of G(A)/M G(A). Ordered increasingly and padded on the left by ones, the true factors are a_i t_i because at every prime these two lists respectively truncate valuations and retain their excess. This avoids treating nonsplit removals as Smith factors.

For the map extension compute [A^-1 v_i] in one full bank. Project onto primes dividing t_i using CRT on the largest true Smith factor e. This multiplication fixes M times the generator. The new generators x_i have orders h_i equal to t_i times the entire part of M supported on t_i. They form a direct sum J since at each prime the elements of order that prime from the lifted cyclic factors are unit multiples of the corresponding independent elements of M G(A). Also M J=M G(A). Compute rows U_i pairing to delta_ij / h_j on x_j using the tall character solve at modulus e, with numerator columns e x_j. The kernel condition holds by independence. Project each row onto the prime support of its h_i. On G(A)[M] the value of this row has order dividing h_i by prime valuations. This remains true on the whole group since G(A)=J+G(A)[M]. Hence the rows define a retraction with kernel K killed by M. Obtain high coordinates h_i U_i A^-1 modulo h_i by one full left bank.

For the low generators use the kernel of the stack of A and U modulo M, mapping z to [z/M], by modular Smith. For low coordinates use exactly the integral one-step quotient of base Section 8.2. With P_i=h_i x_i reduced, U' reduced rowwise modulo h_i, let T1 be upper unit triangular with entries above the diagonal (U' P)_ij mod h_j. Append the top block A P diag(1/h_i) and bottom blocks -U', (T1-U' P) diag(1/h_i) to A. These are integral by the pairings and divisibility. This matrix equals diag(A,I) times

    Z = [ I  0 ] [ I   P  ] diag(I,diag(1/h_i)).
        [-U' I ] [ 0   T1 ]

Its inverse change Z^-1 is integral. On fractional classes the map x -> [Z^-1(x,0)] has kernel J by the determinant ratio and maps K isomorphically to the new group. The bottom row length sum is soft O(N) since sum log h_i <= N. The top added columns have entries bounded by nH. Thus compute all fractional label columns of this quotient in O(n^a) batches at precision T. Apply Z^-1 modulo M to the low generators and use the character solve at modulus M to read off their coordinates on the label columns. The product A P uses O(n) digit columns by the order sum. U' P costs soft O(n r N) by scalar products. All modular computations at M cost soft O(n^tau T). No high row or column bank depends on intermediate results from its own bank.

Finally sort the cyclic orders by gcd and lcm comparators in a logarithmic-squared depth bitonic network. For orders d,f swap primary components supported on d/gcd(d,f) by a CRT idempotent modulo lcm(d,f), on the generators and on their integer coordinate rows. This sorts each valuation and preserves inverse coordinates. Per level the lengths sum to soft O(n(N+n)) including the vectors. Remove unit padding. The resulting generators [P_i/s_i] give a reduced massager since the dual rows pairing to delta_ij/s_j exist by character extension, and A P_i is zero modulo s_i. The columns A P_i/s_i and the coordinate rows give the inverse quotient maps. No full unimodular multipliers are claimed.

**Hermite corollary.** For an order m matrix of column-length sum L, split columns at bitlength ceil(L/m)+ceil(log(2m)) by auxiliary digit variables, as in base Section 3. This preserves the fractional group on projection because the new variables are integral multiples of the old ones. Thus after dropping added unit factors the massager costs soft O(m^2.832 (L/m+log(2m))). In [Labahn and Storjohann, Sections 4 to 8, Lemmas 45 to 47](https://arxiv.org/html/2605.07784v1#S8) replace the square massager calls of HermiteBasis on the full index by this algorithm, as in base Section 9. Their other work is deterministic at soft O(n^tau h). Widths m halve and the node log determinants sum to at most N per level. Each node's two Hermite inputs have length sums O(m+node log determinant) by the Hermite inequalities. The added cost per level is therefore soft O(m^1.832 (N+n log(2n))). This proves the claimed corollary with that external reduction. Transpose for the column convention. Singular normal forms are outside the claim.

## 9. Checks and limits

Run `python3 -IB verify.py` here (or `bash replay.sh`). The checker uses elementary rational arithmetic and small forced thresholds. It tests identities and decisions, not the asymptotic costs, fast arithmetic primitives or the external Hermite reduction. It is not a fast implementation. The exponent improvement rests on the preceding deterministic operation counts. Neither a matching lower bound nor a reduction to deterministic matrix multiplication time is claimed.

The run completed 528 Smith recoveries, including every nonsingular 2 by 2 matrix with entries in [-2,2], and 625 complementary-minor checks including 129 singular inputs. It exercised 2,261 low decisions, 974 bounded column or row tests, 410 updates including 82 chained updates, 32 dual-row fallbacks, 90 old-column rejections, two large forward images and two prefix crossings. A constructed all-zero residue passes the top equations but fails the bottom check. The non-dyadic stress case uses 96 fractional bits for its rounding experiment. The ordinary runs use the proof's prescription. The replay uses one leaf, exact inverses and determinantal divisors, with brute-force reconstruction at small thresholds. It does not exercise the base join tree, quotient-map or Hermite algorithms.
