# Adaptive bounded inverse queries and a triangular presentation for integer Smith form

Research draft, 27 December 2026. Proposed theorem, subject to independent review. Logs are binary. Brackets mean entrywise reduction modulo one. A tilde on O suppresses powers of log(2n) and log(2h). All arithmetic is deterministic.

## 1. Statement

Let A be a square integer matrix of order n >= 1, H = max(1,max |Aij|), h = ceil(log(2nH)), N = nh. In O~(n^2.687 h) bit operations one can compute the signed determinant, including zero on singular inputs. For nonsingular A one can also compute

* the Smith list s1 | ... | sn, a good odd prime and a reduced Smith massager P,
* Y = A P diag(1/si) and coordinate rows L_i modulo si giving inverse isomorphisms between the diagonal cokernel and Z^n/A Z^n,
* with the external Labahn and Storjohann Hermite reduction, square row and column Hermite forms.

This uses available fixed rational bilinear algorithms. It does not attain the matrix multiplication exponent or give full unimodular multipliers. Sections 2 to 7 suffice for the signed determinant. Section 5 separately gives singularity testing and, for nonsingular inputs, the Smith valuations at one fixed odd prime in matrix multiplication time.

The starting points at repository revision 88f494b79 are [short epochs](../deterministic-integer-smith-short-epochs/PROOF.md), [the earlier construction](../deterministic-subcubic-integer-smith-and-hermite/PROOF.md) and [the polynomial argument](../deterministic-polynomial-smith-and-compact-quotient-maps/PROOF.md). We retain the bounded inverse, quotient borders, balancing idea and certification tree. No fast primitive integer kernel tree is assumed. The changes are as follows.

1. Store each accepted dual row on **every base label**. Later queries add reduced scalar corrections before reconstruction. All newly appended coordinates of a column query are known exactly, which eliminates high precision checks against long rows. A failed dual test increases the order sought geometrically. The total precision of adaptive vector queries is O~(N).
2. Use a fixed prime and peel its whole primary part in doubling rounds via inverses of bordered matrices. There is no bank of full solves in the singularity or prime search.
3. The bottom part of the border numerators gives **all relations** on the removed labels. Intersect their span with M times the original group by a small modulus kernel. The remaining large Smith problem has order O(n^.686) and total column length O~(N). This replaces the full inverse banks for the Smith list and maps.

### Prior results and dependencies

Primary literature checked on 27 December, including searches for late 2026 work. The search cannot certify priority.

* [Labahn and Storjohann, §11, (109)](https://arxiv.org/html/2605.07784v1#S11) ask for deterministic matrix multiplication time even for the largest factor. Their square Hermite result and [Birmpilis, Labahn and Storjohann, JSC 2023](https://arxiv.org/abs/2111.09949v2) on Smith multipliers use Las Vegas randomization. See also [the deterministic single solve](https://doi.org/10.1145/3326229.3326263) and [the 2020 Smith paper](https://cs.uwaterloo.ca/~astorjoh/issac20.pdf).
* [Reuter, August 2026](https://arxiv.org/abs/2608.21932) gives a deterministic determinant bound using n by n times n by n² multiplication. [Li, Hexagon, December 2026](https://hexagonmath.org/2612.07964v1) gives a cubic integer inversion bound. These do not supply a faster general deterministic determinant algorithm here. [Storjohann, JSC 2003](https://cs.uwaterloo.ca/~astorjoh/jlift.pdf) treats high-order polynomial lifting, and the integer determinant algorithm in [Storjohann, 2005](https://doi.org/10.1016/j.jco.2005.04.002) uses randomization. No optimal deterministic integer inverse kernel factorization is used.
* The non-elementary algorithmic inputs are fast scalar integer arithmetic, fixed matrix multiplication algorithms, modular Smith with transformations as detailed below, and, only for the last corollary, the deterministic part of the Hermite reduction. We use ordinary Smith structure over Z, elementary CRT, prime counting, and standard fast field elimination. The new reductions are proved below. The checker uses elementary substitutes for the fast primitives.

## 2. Cost conventions

The previous 2.832 analysis took a=.46 and b=.54. Its rebuild exponent was tau+a and it packed n^b full-precision solves into a width n^(1+b) product, charged .92(2.795)+.08(3.251)=2.83148 by interpolation of the 1.5 and 2 shapes. Decreasing a increases that width. Here the aim is instead to balance tau+a with 2+b, with a+b=1. The equality gives a=(3-tau)/2.

Take a = .314, b = .686, tau = 2.372, T = ceil(n^a) h, k = ceil(n^b). Round powers upward. We will have O(n^a) leaves, O(n^b) deletions, and O~(N) summed bit budgets. Hadamard gives |det A| <= 2^N. A short entry has O~(h) bits.

[Williams, Xu, Xu and Zhou, Table 1](https://arxiv.org/pdf/2307.07970#page=3) give square exponent below 2.372 and dual exponent at least .321334. Use 2.0005 for n by n times n by n^.314, with slack. Fixed exact rational bilinear schemes suffice by the asymptotic rank formulation, taking sufficiently large fixed tensor powers and interpolating fixed degenerations. Their dimensions may be padded to recursive powers at constant cost. Recursive linear combinations are covered by the ranks up to logarithms by the flattening bounds. Clearing a fixed common denominator per level and dividing at the end adds O(log n) bits on integer inputs. Thus composite rings are supported by multiplying representatives. Transposition and permutations of the multiplication tensor are allowed.

In particular, a short square times one vector of w >= h bits, on either side, costs

    O~(n^2.0005 h (1 + w/T)).

Split the vector into h-bit digits and group n^a digits at a time. Balanced recombination is quasi-linear in digit volume. The same applies with short entries of polylogarithmically greater length. A bank with O~(n) total digit columns fits O~(n^tau h). This simple blocking avoids interpolation at variable precisions. A long-vector cost charged over O~(n^b) tests with sum w = O~(N) is at most O~(n^2.6865 h).

Use deterministic quasi-linear integer multiplication, division, gcd, extended gcd and stopped extended Euclid. For a residue y modulo Q, reconstruction under |p| <= C, 1 <= q <= D, Q > 2CD, gcd(q,Q)=1 is unique for reduced p/q. Indeed yq-jQ=p implies j/q is a convergent to y/Q with error <1/(2q²). The next denominator exceeds Q/C-q > D by the consecutive convergent error bound, unless exact. Test the last convergent with denominator <= D, checking the bounds and congruence. A vector lcm test stops at its cap. Given integers of gcd one together with d, a balanced extended gcd tree propagated down modulo d gives Bezout coefficients in O~(number of entries times log(2d)) on reduced inputs. The full part of m supported on t is gcd(m,t^ceil(log m)), using modular powering. Handle m=1 separately.

Use [Storjohann, ETH 13922, Lemma 7.14 and Corollary 7.15](https://cs.uwaterloo.ca/~astorjoh/diss2up.pdf) for square Smith with invertible transforms over Z/q in O~(s^tau log(2q)) bits for order s. Gcdex uses extended gcd and unit lifting modulo a divisor by setting the lift to one on the complementary prime support. For Stab(a,b,c), divide a,b,z=gcd(q,c) by their joint gcd. Choose the coefficient of the new b equal to one on the full support of the new a in the new z and zero on the coprime complement. The resulting combination is a unit modulo the new z. No factorization is needed. A kernel is obtained by scaling right Smith columns by q divided by each pivot, using q as the zero pivot. A soluble system is solved by division after transforming. To retain r generators of a wide r-row matrix, pad to a square with zero rows, take the right transform, and keep the first r columns of the original matrix times this transform. For O(n) columns this fits the square n cost. Modulus one means the trivial group throughout.

## 3. Short presentations and the quotient operation

Write G(B) = [B^-1 Z^m], identified with Z^m/B Z^m by the right side, for nonsingular B. A label is a right side. For an order d class [v/d] in G(B), choose an integer row u reduced modulo d with uv = -1 mod d. This is possible by primitivity modulo d. Integer shifts of v/d are free. Use

    Z = [ I  v/d       ]       Z^-1 = [ I+vu  -v ]
        [ u  (1+uv)/d  ]              [ -du    d ]
    B+ = diag(B,1) Z,          P = [ I+vu ; -du ].

Here and below a semicolon in a matrix stacks rows. Direct multiplication proves the inverse formula, integrality of B+, and det B+ = det B / d. Old label classes map by P. The added label is integral, so this is onto. It kills [v/d] and the size ratio proves that its kernel is exactly that cyclic group. Later labels have orders dividing their earlier orders. Only d > 2^T is removed. Thus r <= N/T <= n^b and sum log d <= N.

When a modular Smith operation on common numerators modulo q gives independent generators of orders d_i in decreasing divisibility order, take v_i by dividing each transformed column by q/d_i. The corresponding negative left row pairs to -1/d_i on its generator and zero modulo one on each other generator. Reducing this row modulo d_i preserves those later pairings because later orders divide d_i. The later generators therefore survive unchanged modulo one with an appended zero. Extend planned rows by zeros too.

### 3.1 Online shifts in quadratic time per insertion

Let R be unit upper triangular with leading I_n. At deletion j append -v_j/d_j above its diagonal, using the chosen shifts. The permanent matrix B satisfies

    B R = [ A  0 ]
          [ W  J ]

where W has rows given by the first n entries of u_j, J is lower triangular with diagonal 1/d_j. Indeed the new column cancels above the new row, and the new row on old indices is u_j R_old. We need R and its inverse bounded by 2^O(log² n).

Use a dyadic tree of size m a power of two between 2n and 4n. At every split of every prefix into blocks [L C ; 0 F], maintain max |C F^-1| <= 1 entrywise. For a new right column first settle its right part z recursively. Choose the entries c above it by integer shifts so c - C F^-1 z has max norm <= 1. A column in the left half just recurses there. This yields the condition by the block inverse formula. The identity prefix is admissible. From C=(C F^-1) F and inverse cross block -L^-1(C F^-1), both max norms are <= K=m^ceil(log m) by induction on height.

Here is the precision detail for the online choices. Store the true entries and their approximations rounded to p=100 ceil(log(2m))² fractional bits. Compute F^-1 z by back substitution with the rounded inputs and unit diagonal, rounding each solved component to p fractional bits. All inputs individually have magnitude <= K by the already settled splits. With epsilon=2^-p the rounded F differs in row sum norm by at most m epsilon. Since ||F^-1||_infty <= mK, the perturbed inverse has row sum norm <= 2mK by the geometric series. The computed solution has residual <= epsilon against the rounded data, so its error in max norm is <= 2mK(2 epsilon + m epsilon mK²). The same bound on each trailing solve controls intermediate lengths. Multiplying by rounded C and rounding once more gives error <= m(K+1) times that bound plus m epsilon mK² + epsilon < 1/8. Rounding the prescribed residue too and using a nearest integer shift therefore gives the required bound of one on the true data. Each insertion uses O~(n² + n log(2d)) bit operations. In particular no exact dyadic inverse with a linearly growing denominator is computed.

The displayed identity now bounds every top entry by 2^O(h+log² n) and bottom row j by 2^O(log(2d_j)+log² n), including all later columns. Form Bv/d in the original square by the vector cost of §2. All other scalar products and divisions cost O~(n N + n r log(2d)) per insertion by summing input lengths, including the border. Hence their total is O~(n^(2+b) h).

### 3.2 Expanding long rows or columns

A matrix of order m with row length sum L can be made short at length O(L/m + log(2m)) in dimension O(m). Split each long row into signed digits in this radix (base two to the chosen length). Add Horner tail equations z_j = f_j x + radix z_(j+1) and use f_0 x + radix z_1 in the main equation. For a column split use variables x_j = radix x_(j-1) and digit columns instead. The auxiliary block is unit triangular, with Schur complement the original matrix. Its auxiliary equations force the added variables modulo one to be integral combinations of the old ones, so projection identifies the fractional groups. For permanent B expand only the bottom rows at a short length large enough for dimension O(n). In particular all original labels are retained. For a new border on an expanded matrix use the same u on permanent positions and zero elsewhere. Use the same shifts there and centered auxiliary coordinates for v/d. Elimination of the old auxiliary block still gives exactly the new permanent border, since the appended column after elimination is Bv_perm/d and the new row ignores auxiliaries. Projection remains an isomorphism by the same unit block. Temporary matrices can stay implicit.

## 4. A bounded inverse oracle

Suppose an odd prime p of O(h) bits avoids the determinant of short U of order m=O(n). Take h0 at least ceil(log(2m max(1,max |Uij|))), short, and X the smallest power of p >= 2^(4h0). Use the double-plus-one lift of [Pauderis and Storjohann, §3](https://cs.uwaterloo.ca/~astorjoh/issac12unicert.pdf), also used by Birmpilis et al., Li and the starting drafts:

    D1 = centered inverse mod X,        R1 = (I-U D1)/X,
    Cj = centered(D1 Rj² mod X),
    R_(2j+1) = (Rj²-U Cj)/X,
    D_(2j+1) = Dj(I+X^j Rj) + X^(2j) Cj.

Field elimination and Newton doubling give D1. Substitution gives U Dj=I-X^j Rj. Writing H0=max(1,max |Uij|), the entry bounds mH0 on Rj and X^j on Dj follow inductively from m(mH0)²/X <= mH0/2 and X^(-j-1)+m²H0/X <= 1/2. Keep only the short matrices Rj,Cj,D1. At t=2^i-1 with t log X > 2m h0 we have

    Y = U^-1 Rt = (U^-1-Dt)/X^t,    max |Yij| <= 2,
    UY = Rt integral,               YU = (I-Dt U)/X^t integral.

The bound uses cofactors and integrality on the right uses two-sided inversion. X^t [Y]=[U^-1], so their images and all label orders agree. All rational denominators here are units at p. Preprocessing takes O~(n^tau h). Apply Y or U^-1 on either side modulo any required power Q of p of O~(N) bits by taking the next lift index covering it and using the recurrence modulo Q. Each step calls its predecessor once and otherwise uses only short matrix products and scalar shifts. A vector at precision O~(w) with entries of O~(w) bits has the cost of §2. A bank of total O~(n) digits at one precision costs O~(n^tau h). Extend the stored lift if necessary.

A basic test used repeatedly is as follows. Suppose a true vector y has max norm <= C, Uy integral, and residues known modulo Q. Reconstruct under common denominator <= D and numerator bound CD, with Q a power of p greater than both 2CD² and 2m H0 CD. If a candidate y' of that size passes reconstruction, denominator, magnitude and congruence checks, then q U(y'-y), q the candidate denominator, is integral, zero modulo Q and smaller in magnitude than Q. Thus y'=y. Failure certifies order > D. The row version uses yU. More generally if the top equations are U y + V z integral for an exactly known z, the same argument applies when the candidate agrees **exactly** with z in the extra positions. The difference cancels V z irrespective of its size. No dense verification product is needed.

## 5. Fixed-prime peeling and singularity

This section takes an arbitrary input, possibly singular. Set p=3. Maintain a square C initially A and a removed exponent s initially zero. If 3^s > 2^N return singular. Compute f = nullity of C modulo 3 and a maximal minor on row and column sets I,J. If f=0 then C is nonsingular and det A = 3^s det C. Otherwise form

    B0 = [ C       E_(I complement) ]
         [ E_(J complement)^T   0   ].

Its determinant is the selected minor up to sign, so it has a good prime even if C is singular. Use w=h,2h,4h,... in consecutive rounds. Compute the last f columns [X ; W] of B0^-1 modulo 3^w by §4, using the unscaled inverse, with X of height n. The bottom block is zero modulo 3 because C has rank n-f there. More explicitly the map v -> Xv identifies ker W and ker C over Z/3^w, with inverse x -> E_(J complement)^T x, directly from B0. This proves W=0 modulo 3 by counting. It also proves X has a left inverse.

Take Smith of W modulo 3^w, with pivots 3^e_j (e_j=w for zero) and matching right columns t_j, in decreasing e_j order. All e_j >= 1. Put x_j = X t_j. They are independent modulo 3 and C x_j = 0 modulo 3^e_j. Their classes [x_j/3^e_j] generate exactly the fractions killed by 3^w whose images by C are integral, by the kernel identification. This holds even for singular C.

Choose distinct pivot rows i_j by elimination on these columns, using only earlier columns to change a later column and scaling by units modulo 3^w. Arrange ones on the pivot diagonal and zeros in all earlier pivot rows of a later column. Such elimination is possible by independence modulo 3. It preserves the fractions' subgroup since e_j is nonincreasing. Reduce each result modulo its own 3^e_j to [0,3^e_j), so the zeros and ones are literal. Replace column i_j of C simultaneously by C x_j / 3^e_j for these modified vectors. The right change of basis has determinant 3^(-sum e_j) by its triangular pivot submatrix in the same row and column order. Its columns span exactly the enlarged domain containing Z^n and the stated fractions. Indeed the old pivot vectors belong to that span by back substitution in the integral unit triangular pivot submatrix of the numerators. Set s += sum e_j.

For clarity on the round count, a Smith decomposition over Z of C identifies this enlargement with dividing each nonzero Smith diagonal by gcd(diagonal,3^w), leaving any zeros. Indeed in Smith coordinates the allowed domain has basis e_i/gcd(diagonal_i,3^w), treating gcd(0,3^w)=3^w. Any two bases differ unimodularly. Thus the next nullity is at most the number of e_j=w, and in fact counts the old valuations strictly above w, including infinite ones. The determinant identity remains valid in singular cases. The overrun test cannot reject a nonsingular input by Hadamard, and a persistent positive nullity eventually triggers it. In any executed round after the first, f w <= 2N since the preceding round removed at least f w/2 powers and s <= N. The first round has f w <= N. Consequently only O(log(2n)) rounds execute and w=O(N).

Each replacement grows the max entry by at most n, so C stays short. The solve and product C times the numerators cost O~(n^tau h) per round by f w <= 2N. Smith of W and pivot elimination cost O~(n f^(tau-1) w). For the latter, recursively normalize the first half, choose the remaining pivot rows after eliminating its pivot block from the second half by a triangular solve and multiplication, then recurse on the remaining rows. All pivot divisions are by units. In this recursion the pivot multipliers must also act on rows outside the chosen subproblem. Retain the f by f column transform, composing its diagonal subblocks and off-diagonal update by the same products. Blocking tall products into squares gives O~(n f^(tau-1) w) work at the root and a geometric sum over levels since tau>2. This proves a fixed-prime reduction in O~(n^tau h) bits. It works for any fixed odd prime with the same conservative stopping test, replacing 3 by that prime. The empty minor at rank zero is one.

In fact on a nonsingular input we recover every Smith valuation at this prime. In each round sort the e_j increasingly and pad to n on the left by zeros. These are precisely the old valuations truncated at w, by the kernel isomorphism and uniqueness of the cyclic type. The new valuations are the positive excesses, with zero padding, by the domain computation. Both operations preserve sorted order. Sum the padded lists entrywise over the rounds. This observation does not require the global Smith procedure.

Call the supplied-prime determinant algorithm of §§6 and 7 on the resulting C and multiply by 3^s. For Smith computations on the original nonsingular A, sieve the first N+1 odd primes and select one avoiding the now known determinant. Their lengths are O(log(2nh))=O(h) and their product exceeds 2^N. A sieve and balanced product and remainder trees cost O~(N) by prime counting. There is no recursive call to prime search in the supplied-prime determinant algorithm.

## 6. One lift per epoch

Assume a good prime. Every subsequent determinant divides the preceding one. At the start of a leaf or after a restart on that leaf expand the current permanent B to U as in §3.2 and build §4 once. Take m=dim U and take the k or fewer leaf labels among the first n right sides. Use the temporary presentation V_i starting at U after i deletions in this epoch. All its appended labels are integral. Let Y_i denote a representative of the current classes for **all m base labels**, scaled as in §4. Thus Y_0=Y and [Y_(i+1)] = [P_i Y_i]. These classes equal those of V_i^-1 [I_m ; 0] up to multiplication by the fixed unit X^(-t) in the fractional group. In particular V_i Y_i is integral. They generate G(V_i).

For each accepted deletion store

    a_j = [ v_j ; -d_j ],      z_j = [u_j Y_j] in [0,1)^m.

Pad a_j by trailing zeros when needed. The entire invariant is

    [Y_i] = [ [Y ; 0] + sum_(j<i) a_j z_j ].                      (1)

This follows by applying P_j. There is no need to evaluate any dense correction matrix except on the current leaf. Each z_j has a known common denominator e_j, the order of the tested row. We will enforce log e_j = O(log d_j).

### 6.1 Two adaptive oracles

**Row.** Given an integer row u on the current variables, let u0 be its first m entries. For row-order budget 2^w and input length at most O(w), use the rational representative

    y = u0 Y + sum_j [ (u a_j) z_j ].

It is congruent to u Y_i. Its product on the right by U is integral. Indeed each z_j is congruent to an integer row times Y by (1) inductively, and YU is integral. Its magnitude is <= 2m max(1,max |u0|)+i. Compute residues from the single base row application and the exact scalar corrections, reduced separately before addition. The §4 row test at O~(w) precision gives the exact row or proves its order exceeds 2^w. Taking its fractional part gives a new z on success. Large coefficients in a_j affect scalar costs only.

**Column.** For an integer m-vector c of length O(w), put t_j = [z_j c] and take

    y = [Yc ; 0] + sum_j [a_j t_j]                                 (2)

where the first bracketed stack is literal, without reduction, and the other brackets denote fractional parts. This represents Y_i c, has magnitude <= 2m max(1,max |c|)+i, and V_i y is integral. All i added entries are known exactly from the corrections. Compute top residues by a base column application and exact scalar corrections. Test the bottom entries' orders and reconstruct the top at bound 2^w, checking the joint lcm. The last observation in §4 proves correctness because the first m equations have unchanged leading block U. In particular a long old border never dictates the new query precision. A large exact bottom denominator can immediately reject.

Both tests cost one vector application at precision O~(w), plus O~(n N + n r w) scalar bits assuming the stated bound on prior e_j. For example compute u a_j or z_j c by common-denominator dot products for each j. Then reduce each of the O(n) corrections for that j modulo one and convert to the requested residues. The lengths charged per entry are O~(log d_j + log e_j + w), with log d_j covering shifted numerators up to logs. Exact bottom sums in (2) must use a common denominator of at most O(N) bits. For each of the i positions add the i summands by a balanced rational tree in O~(N) bits per position, since their summed denominator lengths are O(N). This fits the scalar bound. There is no sum of unrelated denominators in the lifted matrix products.

### 6.2 Finding the next deletion cheaply

For the selected leaf maintain (2) for the individual coordinate vectors, top residues only at a fixed power Q of p of O~(T) bits sufficient for §4 with C=2+2n, D=2^T. Initialize by one k-column bank. Store the exact bottom entries. On each deletion add [a_j z_j] on this leaf to the top residues. In the bottom positions keep exact fractional parts. End an epoch when the sum of log d over deletions therein reaches k h, rebuilding from the current permanent B on the same leaf. Test the threshold by product comparison, skipping the update on a terminal deletion. This accounts for at most N/(k h) extra lifts.

Within an epoch store the i by k bottom numerators modulo E_i = product of accepted e_j to date. Before each retry i <= k h/T and log E_i = O(k h). To update, multiply the old numerators by the next e_j and add the correction numerators scaled by E_i, reducing modulo E_i e_j. Reducing the bottom entries modulo one preserves integrality and the difference argument. Literal updates and checking the reduced denominators by gcd cost O~((1+k h/T) k² h) per retry, exponent 3b-a = 1.744. Top entries remain bounded by 2+i.

At each retry run §4 on every column of the leaf with the exact bottom test and common denominator cap. The top reconstruction cost is O~(n k T) = O~(n² h). If one column fails it has order > 2^T and is the next search seed. Otherwise accumulate the lcm of the orders. If <= 2^T, certify this leaf and finish. At the first crossing the prefix lcm q is <= 2^(2T). Construct one class of order q in O~(n k T) bits. For two accumulated orders d,f put g=gcd(d,f), m=lcm(d,f) and take the CRT idempotent on the full part of m supported on d/g. Use the first vector there and the second on the complement, by a linear combination modulo m. This realizes the larger valuation at every prime and hence order m. Iterate up to the crossing. It is unnecessary to compute a Smith transform on a crossing prefix.

### 6.3 Geometric promotion and the precision charge

For a failed column use the column oracle with doubling bit budgets starting at T until successful. For a crossing use its known generator. Suppose the current candidate has exact order d > 2^T. Choose u by Bezout on its permanent projection, zero on auxiliary entries. Projection preserves order. Run the row oracle with initial bit budget 2 ceil(log d). Its order e is divisible by d because the row pairs to -1/d on the candidate and the base labels generate the group.

If the initial test succeeds, accept this candidate and store z of order e, with log e <= 2 ceil(log d). Use the shifted permanent vector and its temporary lift for the border. A shifted temporary representative is obtained just by shifting the known candidate on the permanent positions and centering the other positions. If the test fails, double the row bit budget until the exact row is known. Its primitive numerators give, by a balanced gcd, an integer label c with entries reduced modulo e pairing to 1/e. The column oracle starting at ceil(log e) and doubling yields a new candidate of order d' divisible by e. Hence log d' > 2 log d. Repeat with this candidate. This proof includes the case where the promoted label is outside the leaf. A quotient anywhere preserves all earlier certificates.

Orders divide the current determinant magnitude, so all loops terminate. In each doubling search the total bit budgets are bounded by a constant times the final successful length plus the initial one. The promotion lengths grow geometrically until the accepted d. Thus all adaptive vector budgets sum to O(N) up to rounding and logs, with O~(n^b) attempts. Stored e_j have the promised bound. In particular no full solve is blindly charged to every failure.

For clarity, the top leaf updates cost O~(n k (T+log d_j+log e_j)) per accepted deletion, summing to O~(n k N). The bottom updates use the caps above. Summed scalar terms from §6.1 are O~(n^(2+b) h), including the n r w term. Every retry certifies a leaf or makes a deletion. Preparation of O(n^a) epochs costs O~(n^(tau+a) h), and all vector calls together cost O~(n^2.6865 h).

## 7. Joins and the determinant

Partition the n original labels into consecutive leaves of width k except possibly the last. Apply §6 to each. In a balanced binary tree join certified children with annihilators x,y using q=lcm(x,y) <= 2^(2T). The current combined subgroup is killed by q since quotients preserve annihilators. Expand the current permanent presentation and reconstruct the node's columns at budget 2T by §4 in batches of width k. Project to permanent coordinates. The scaled classes span the same subgroup because X is a unit. Put them over q and compute modular Smith with transforms on the tall common numerators. Remove all resulting independent orders >2^T in decreasing divisibility order by §3. Since the deleted summands lie in this subgroup, their direct sum is exactly the kernel there. The largest surviving order or one certifies the parent. There is no disjointness assumption on the two children. An unpaired child can just be promoted.

For a node of width j, compress blocks of j rows by padded square modular Smith in a binary tree, retaining j active rows and undoing the column operations. Dropped rows are zero after invertible row operations. Track the j active left selectors through the tree by multiplication on j-column blocks. Final square Smith gives the needed left rows and full right transform. Including forming the new generators, this costs O~(n j^(tau-1) T). Each level sums j to at most n, so the cost is O~(n^tau T) per level. There are O(n^a) nodes and O(n^a) query batches per level. Border work is included in §3. The root gives an annihilator M <= 2^T of the final G(B), since the extra labels are integral. Modular Smith on B modulo M yields its whole cokernel because M kills it. Multiply its order by all deleted d_j to get |det A|. Reduction of A modulo the good odd prime resolves the sign.

This completes the supplied-prime determinant algorithm. In conjunction with §5 it gives the signed determinant on all inputs. In particular neither an assumed prime nor the reconstruction below is needed as an external oracle.

## 8. A compressed presentation for the large factors

For now assume any multiple M of the final annihilator with log M = O(T). Write V for the final top right block of B. Define D = diag(d_j) and split the last r columns of R D in the following dimensionally explicit sense:

    [ F ; L ] = R[:,n+1:n+r] D,         A F + V L = 0.

F and L are integral. L is upper triangular with diagonal d_j. Each column j of this stack has O(log(2d_j)+log²(2n)) bits per entry. Let G = G(A) in label coordinates, and let phi(w) be the class of Vw.

**Relation lemma.** The image of phi has order product d_j and its full relation lattice is L Z^r. Indeed projection to the first n rows maps the cokernel of B onto Z^n/(A Z^n + V Z^r). It is injective because every bottom coordinate label is integral in B^-1, and top relations lift using the corresponding columns of B. Hence the image order is |det A|/|det B|. The identity above supplies relations of this same index. It follows also that MG is contained in the image.

Compute the lattice

    Lambda = {w in Z^r : Vw = Az mod M for some z}.

This is phi^-1(MG), contains M Z^r and L Z^r, and is generated modulo M by projection of the kernel of [V,-A]. Use §2 on this kernel to keep r generating columns. Compute an upper triangular column Hermite basis H of Lambda. Then

    MG is isomorphic to Z^r / S Z^r,       S = H^-1 L,

by the map y -> phi(Hy). The matrix S is integral. This is a relation presentation for MG even when none of the deletions split. For r=0 take MG trivial. For M=1 use H=I.

### 8.1 Constructing a small S

Here are details to avoid a hidden coefficient explosion in triangular division. From the r generating columns modulo M one can compute H in O~(r³ T). Work from the last row up. At each step take that row's gcd with M and use invertible two-column extended gcd transforms and unit normalization modulo M to put the gcd g in one column and zeros in all others. Use a zero column and g=M if the row is zero. Lift that pivot to integer last entry g, upper entries in [0,M). The remaining lattice in the preceding coordinates is generated modulo M by the other columns and (M/g) times the pivot's upper part. Indeed any combination zero in the last coordinate modulo M uses a multiple of M/g of the pivot, and M times every coordinate is available. Thus the active width stays <= r. Recurse. Reduce the upper part of each pivot against the earlier basis from bottom to top to put entries in row i in [0,Hii). To bound reduction arithmetic one may during this reduction keep unprocessed coordinates modulo M, since their M multiples are available. This proves the claimed cost and the normalized matrix diag(Hii)^-1 H is unit upper triangular with entries bounded by one.

Replace H by another basis such that this normalized matrix and its inverse are bounded by 2^O(log² n). Apply §3.1 to its columns left to right with one modification. At row i of a new normalized column, after all lower entries have been settled, a multiple of the earlier finalized column i effects any required integer shift while leaving those lower entries unchanged. The recursive prescription of §3.1 works bottom to top, since at a split the target C F^-1 z is already known before processing the upper rows. These shifts are exact integer column operations on H. Intermediate coefficients are short: the multiples chosen on a trailing interval solve a triangular system with the earlier normalized principal block there and right side the difference between original and finalized trailing entries. Its inverse is a subblock of the earlier inverse, bounded as in §3.1. Thus the multiples and intermediate normalized entries are bounded by 2^O(log² n). Use exact H entries with p-bit rounded normalized values for shift decisions. The cost fits O~(r³ T).

Now H^-1 is bounded by the same quasi-polynomial since H is the product of its diagonal and the balanced normalized matrix. Therefore column j of S has length O(log(2d_j)+log²(2n)). Solve H S = L by exact back substitution. The length of intermediate products in column j is O~(T+log d_j), so the total scalar cost is O~(r²(N+rT)) = O~(r² N). The balancing was applied to the basis of Lambda only. The relation columns L are unchanged.

### 8.2 Recursion and actual generators

For r>0 compute a reduced massager for S recursively after §3.2 column expansion at length O~(N/r). Drop added unit factors and project the fractional generators. This is a call of order O(r). Below a fixed absolute cutoff use ordinary fixed-dimension integer elimination or the following explicit base case. Compute the determinant by expansion, take Smith over its absolute value on the original matrix with transformations, and use the kernel columns divided by that modulus for fractional generators. Their cyclic orders are the Smith factors since the modulus annihilates the group. For determinant one use unit factors. Fixed-dimension costs are O~(h).

Write these generators as x_i = p_i/t_i in G(S), ignoring units. Their images in G(A) in fractional coordinates are exactly

    g_i = [A^-1 V H S x_i] = [-F x_i].

Indeed S x_i is integral, H S=L and A F=-V L. Consequently g_i are independent generators of MG of orders t_i, with no long integral labels needed. Compute the product column by column modulo t_i. The scalar cost is O~(n r N) because the lengths of columns of F sum to O~(N) and sum log t_i <= N. This is at most exponent 2+b.

The square Smith list alone now follows by multiplying the ascending lists of G/MG and MG, each padded on the left by ones to n. In a cyclic decomposition these replace each true order s by gcd(s,M) and s/gcd(s,M) respectively, both preserving divisibility. G/MG is obtained by modular Smith of A modulo M.

## 9. Massager and inverse maps

Run the supplied-prime construction through §7 on A and A^T and take M to be the lcm of both residual annihilators. It has at most 2T bits up to rounding. Apply §8 on both sides. The dual group G* in label coordinates is Z^n/A^T Z^n, paired with G by (c,b) -> [c^T A^-1 b]. The two groups have the same order, and vanishing against every label forces an integral inverse image, so the pairing is perfect.

### 9.1 Lift only at each generator's own precision

Use each reduced g_i in [0,1)^n. Compute its short integral label y_i=A g_i by digit products, using sum log t_i <= N. Since its class belongs to MG, solve A z_i = y_i mod M simultaneously by §2, choose residues, and put b_i=(y_i-A z_i)/M. These are short, with entries bounded by 2nH. Their classes satisfy M [A^-1 b_i]=g_i. Compute [A^-1 b_i] by §4 using budget ceil(log(M t_i))+1, applying bounded Y to b_i and multiplying back by X^t modulo the reconstructed denominator. For the magnitude in reconstruction use 2n max(1,max |b_i|). The sum of the budgets including input lengths is O~(N+rT)=O~(N). The §2 vector bound suffices, or group by dyadic precision for O~(n) digits per group.

Project each lift by a CRT idempotent on modulus M t_i onto prime support of t_i. This fixes its M multiple. Write the resulting fractional generator as x_i of order h_i. For every p dividing t_i its valuation of order is v_p(t_i)+v_p(M), and there are no other primes. Thus h_i is t_i times the full part of M supported on t_i. The x_i generate a direct sum J: at every prime the order-p elements of the cyclic factors are unit multiples of the corresponding independent order-p elements of the g_i. A nonzero kernel would have an element of prime order. We have MJ=MG and G=J+G[M]. The identical construction on the other side gives J* in G*. The orders h_i match. Both lists have total length O~(N) by independence. Their integral labels A x_i and A^T x_i* are short after reducing fractions, and obtained by digit products.

### 9.2 Perfect high and low pairings

The restriction J* by J is perfect. For any prime p and any order-p element in J, its p-primary cyclic constituents all have exponent strictly larger than v_p(M). Hence it belongs to MG and pairs trivially with G*[M]. If it also annihilates J*, it annihilates G*=J*+G*[M], a contradiction for a nonzero element. This excludes every nonzero kernel and the orders coincide. The same proof applies with sides interchanged. Consequently

    G = J direct sum K,        K = annihilator of J*,
    G* = J* direct sum K*,     K* = annihilator of J.

Both K and K* are killed by M since multiplication by M lands in J or J* and preserves the annihilation conditions. They pair perfectly. To find K compute the modular kernel of the stack of A and the transposed integral labels of J* modulo M, mapping z to [z/M]. Take the independent cyclic kernel generators from Smith. Do the transpose version for K*. There are no costly high-coordinate computations on an n by n long matrix.

For either perfect pairing, let the primal generators have orders d_j and dual ones d'_i. Form the square table P_ij of pairings by dotting a dual integral label with a primal fraction, using a common modulus q equal to the largest order in that part. The orders of each independent list are in divisibility order (for the high list this follows from t_i | t_(i+1)). Compute coefficients C over Z/q satisfying

    C (q P) = diag(q/d_j) mod q.

Solubility follows from perfectness, and §2 computes them. For the low part all tables and products cost O~(n^tau T) by multiplication modulo M, using q=M instead if convenient. For the high part there are at most r0 = O(n^b) generators. First compute each pairing column modulo its own d_j, then scale to q. This costs O~(n r0 N + r0² N). The small square solve costs O~(r0^tau N), exponent 1+b tau < 2.628.

The jth resulting dual character has order d_j, so d'_i divides d_j C_ji for every i by independence of the dual list. If the reduced dual fractions have integer numerators p'_i over d'_i, the desired coordinate row on all original labels is

    sum_i (d_j C_ji / d'_i) (p'_i)^T mod d_j.

Compute each scalar coefficient first and reduce it modulo d_j. The total high cost is O~(r0² N + n r0 N) by summing both sets of lengths. In the low part one can simply multiply C by the dual numerator rows over the common M, then divide row j by M/d_j and reduce modulo d_j. This uses square products at precision O(T). The two tables act independently since the cross pairings vanish.

Sort all cyclic orders into divisibility order using gcd and lcm comparators in a bitonic network padded to a power of two by units. For a pair d,f exchange the primary components supported on d/gcd(d,f) by CRT modulo lcm(d,f) on the fractional generators and the **integer coordinate values**. Each valuation is sorted and the maps stay inverse. The cost per level is O~(n(N+n)) by preservation of the order product. Drop extra units or pad to n. Taking reduced numerators P_j over the sorted s_j gives a massager: A P_j vanishes modulo s_j, and integer rows pairing to delta_ij/s_j exist. For the latter, each sorted coordinate character into Q/Z is represented on fractional vectors by an integer row, since on labels it has the form L_i/s_i and vanishes on A Z^n, so L_i A /s_i is integral. Thus the rows give the massager left congruences as well. The short integral labels A P_j/s_j and integer coordinate rows are the claimed quotient maps.

### 9.3 Recursion and costs

Each size n call uses only constantly many recursive massager calls of order m=O(r), r<=n^b, with m times their entry lengths O~(N). The logarithms in the size bounds here may be taken to be powers of log(2n) only: §8 uses H with entries of length O(T+log² n) and the columns of S have the explicit bounds there. With c=2.687 the sum of m^c times child heights is O(n^(1+b(c-1)) h polylog(2n)), strictly smaller in exponent than c. Child log heights are bounded by a constant times log(2nh), and the ratio can be made below one half after absorbing any fixed polylog costs in the induction by increasing the fixed cutoff. The §5 determinant call uses no recursive massager. The largest nonrecursive exponents including the common h are

    lift rebuilds and joins, low modular Smith       tau+a      = 2.686
    adaptive vector products                          2.0005+b   = 2.6865
    scalar borders, leaf corrections and high maps    2+b        = 2.686
    small pairing solves                              1+b tau    = 2.627192
    triangular Hermite work                           3b+a       = 2.372

Thus the asserted 2.687 has slack. The former bank exponent omega(1,1,1+b) never occurs. The former rebuild cost per large removal is replaced by a charge to the sum of log d. The remaining tradeoff is between reading/updating the leaf data and the full small-modulus operations. In particular, reducing T alone would increase the number of adaptive vector applications, and each is still charged at least a dense n² short-entry pass in this analysis. Ignoring the small slack of the rectangular primitive, max(tau+a, 3-a) is minimized at 2.686 with the chosen tau, while the actual charged maximum here is max(tau+a, 3.0005-a) = 2.6865 at a = 0.314 (continuous balance 2.68625 at a = 0.31425, still within the cited dual range). Going further by changing that schedule would need an additional idea, for example batching dependent decisions or avoiding the n^tau T operations at the low modulus. This is a limitation of the accounting here, not a lower bound.

For the Hermite corollary use [Labahn and Storjohann, §§4 to 8, Lemmas 45 to 47](https://arxiv.org/html/2605.07784v1#S8) as in the starting draft. Replace square massager calls in the full-index HermiteBasis reduction by the procedure above, using §3.2 on inputs of total column length D to get O~(m^2.687 (D/m+log(2m))) cost at width m. The remaining deterministic work is O~(n^tau h) with fast integer arithmetic. Widths halve and node log determinants sum to at most N per level. The two Hermite inputs per node have length sums O(m+node log determinant) by their column inequalities. Hence the substituted work per level is O~(m^1.687 (N+n log(2n))). Transpose for the other convention. This corollary inherits the external reduction, and no singular normal form is asserted.

## 10. Replay

Run python3 -IB verify.py in this directory. The elementary finite replay checks identities, decisions and exact outputs on forced small thresholds. It is not a fast implementation or a proof of the complexity estimates. It uses no third party package. The cited asymptotic primitives and the external Hermite reduction are outside the replay.

The enabled replay on 27 December completed 841 Smith and inverse-map comparisons against determinantal divisors and exact rational inverse columns, 833 fixed-prime list comparisons and 48 additional comparisons between modular and integral Hermite bases. It tested every 2 by 2 matrix over [-2,2], including 129 singular inputs. It exercised 5,525 cached decisions, 40 promotions with depth up to two, 74 chained updates, 127 restarts, 16 crossings, 11 join deletions and 193 cases with both pairing blocks nonempty. The forced cyclic-four test checks that quotienting its order-two subgroup does not split it. A skew triangular normalization case and both digit expansion orientations are included.

The replay deliberately materializes small lifts, uses exact inverses and integer Euclidean Smith transforms, sometimes starts peeling at one digit, takes X >= (2 m H_0)^4 instead of the bit-length power 2^(4 ceil(log_2(2 m H_0))), materializes the cache update before checking the epoch restart branch, and solves the compressed base problem directly. A seeded generator supplies reproducible extra fixtures only. There are no probabilistic steps in the algorithm. The verifier checks the reductions, not the speed of fast multiplication, the asymptotic recursion or the literature priority. Both -O and -OO must exit nonzero.
