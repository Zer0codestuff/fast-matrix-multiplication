# Wide screening and truncated joins for deterministic integer Smith form

Research draft, 27 December 2026. Proposed reduction, pending independent review. All logarithms are binary. O~ suppresses powers of log(2n) and log(2h). Brackets around rational quantities denote fractional parts unless used to display a matrix.

## 1. Statement

Let A be an n by n integer matrix, n >= 1, H = max(1,max |Aij|), h = ceil(log(2nH)), N = nh. In deterministic O~(n^2.589 h) bit operations one can compute its signed determinant, including zero on singular inputs. For nonsingular A one can also compute

* the complete Smith list s1 | ... | sn, including the largest invariant factor,
* a reduced Smith massager P, the integral labels A P diag(1/si) and coordinate rows modulo si giving inverse quotient isomorphisms,
* via the external Labahn and Storjohann reduction, square row and column Hermite forms.

The same algorithm with the older matrix multiplication estimates of §2 gives O~(n^2.670 h) for all these outputs. For the older line the preterminal vector and wide exponents are also taken from the older rectangular estimates. The two bounds separate changes in the reduction from changes in the available bilinear algorithms. Neither reaches 2.55 or matrix multiplication time. No general unimodular multipliers or singular normal forms are claimed.

The starting point is the repository draft deterministic-integer-smith-adaptive-triangular at 17b206551 (W1). Sections 2 to 5 and 8 to 9 below incorporate its arguments with changed costs. The top-section observation comes from deterministic-polynomial-smith-and-compact-quotient-maps in the same repository. The changes here are in how information moves between adaptive decisions, between join nodes, and across the final threshold.

1. Compute all base residues once with a wide digit product. Send each deletion to later leaves in a binary tree, moving the long shifts to fractional rows before multiplying at bounded precision. Read the expensive bottom coordinates just once per first inspection or failed retry. Retain the successful prefix exactly.
2. Rebuild once per join **level**. Apply the previous deletions of that level by a triangular solve over each node's own small ring. This avoids computing dual orders outside the node. Merge only enough invariant factors to determine every deletion and the next certificate.
3. At the root lower the threshold in a single batch. There is no subsequent need for a short bordered presentation. Multiply high maps using buckets of column lengths and nested output moduli.

### Literature and dependencies

Primary sources checked 27 December 2026. The search is not a priority certificate.
* [Labahn and Storjohann, §11, (109)](https://arxiv.org/html/2605.07784v1#S11) ask for deterministic matrix multiplication time even for the largest factor. Their square Hermite result and [Birmpilis, Labahn and Storjohann, JSC 2023](https://arxiv.org/abs/2111.09949v2) on Smith multipliers use Las Vegas randomization. See also [the deterministic single solve](https://doi.org/10.1145/3326229.3326263) and [the 2020 Smith paper](https://cs.uwaterloo.ca/~astorjoh/issac20.pdf).
* [Reuter, August 2026](https://arxiv.org/abs/2608.21932) gives a deterministic determinant bound using n by n times n by n² multiplication. [Li, Hexagon, December 2026](https://hexagonmath.org/2612.07964v1) gives a cubic integer inversion bound. These do not supply a faster general deterministic determinant algorithm here. [Storjohann, JSC 2003](https://cs.uwaterloo.ca/~astorjoh/jlift.pdf) treats high-order polynomial lifting, and the integer determinant algorithm in [Storjohann, 2005](https://doi.org/10.1016/j.jco.2005.04.002) uses randomization. No optimal deterministic integer inverse kernel factorization is used.
* The non-elementary algorithmic inputs are fast scalar integer arithmetic, fixed matrix multiplication algorithms, modular Smith with transformations as detailed below, and, only for the last corollary, the deterministic part of the Hermite reduction. We use ordinary Smith structure over Z, elementary CRT, prime counting, and standard fast field elimination. The new reductions are proved below. The checker uses elementary substitutes for the fast primitives.

## 2. Arithmetic and parameter choices

Take the following fixed exponents, rounding dimensions upward. The symbols for local matrices are independent of the scalar cost parameters. Write b=1-a and c=1-l. Set

    T = ceil(n^a) h,    k = ceil(n^b),   L = ceil(n^l) h,    K = ceil(n^c).
    schedule        a       l       tau       v         W        target
    primary         .4114   .330    2.2501    2.0001    2.5887   2.589
    older           .342    .297    2.372     2.0015    2.659    2.670

Here tau, v, W are admissible exponents for matrix multiplication with dimensions (1,1,1), (1,1,a), (1,1,1+a) written as powers of n. A short quantity has O~(h) bits. Hadamard gives |det A| <= 2^N.

For the first line use [Multiplying matrices via polynomials, Corollary 4.17](https://arxiv.org/pdf/2610.30054#page=31), over the rationals. See also [Uznański](https://arxiv.org/abs/2610.10494). The bound at width exponent x is 2 up to 1/2 and 1+x+1/(4x) thereafter. In particular 2+a+1/(4+4a) < 2.588530. For the second line use [Vassilevska Williams, Xu, Xu and Zhou, Table 1](https://arxiv.org/pdf/2307.07970#page=3), the bounds at .35 and 1, and interpolation at 1.2 and 1.5 giving 2.536 + (.142/.3)(2.795-2.536) < 2.659. Interpolation tensors the schemes at the two complementary powers of n. These are external arithmetic theorems with strict slack here.

Fixed exact rational bilinear schemes suffice by the asymptotic rank formulation, taking sufficiently large fixed tensor powers and interpolating fixed degenerations. Their dimensions may be padded to recursive powers at constant cost. Recursive linear combinations are covered by the ranks up to logarithms by the flattening bounds. Clearing a fixed common denominator per level and dividing at the end adds O(log n) bits on integer inputs. Thus composite rings are supported by multiplying representatives. Transposition and permutations of the multiplication tensor are allowed.

In particular, a short square times one vector of w >= h bits, on either side, costs

    O~(n^v h (1 + w/T)).

Split the vector into h-bit digits and group n^a digits at a time. Balanced recombination is quasi-linear in digit volume. The same applies with short entries of polylogarithmically greater length. A bank with O~(n) total digit columns fits O~(n^tau h). This simple blocking avoids interpolation at variable precisions. A long-vector cost charged over O~(n^b) tests with sum w = O~(N) is at most O~(n^(v+b) h).

Use deterministic quasi-linear integer multiplication, division, gcd, extended gcd and stopped extended Euclid. For a residue y modulo Q, reconstruction under |p| <= C, 1 <= q <= D, Q > 2CD, gcd(q,Q)=1 is unique for reduced p/q. Indeed yq-jQ=p implies j/q is a convergent to y/Q with error <1/(2q²). The next denominator exceeds Q/C-q > D by the consecutive convergent error bound, unless exact. Test the last convergent with denominator <= D, checking the bounds and congruence. A vector lcm test stops at its cap. Given integers of gcd one together with d, a balanced extended gcd tree propagated down modulo d gives Bezout coefficients in O~(number of entries times log(2d)) on reduced inputs. The full part of m supported on t is gcd(m,t^ceil(log m)), using modular powering. Handle m=1 separately.

Use [Storjohann, ETH 13922, Lemma 7.14 and Corollary 7.15](https://cs.uwaterloo.ca/~astorjoh/diss2up.pdf) for square Smith with invertible transforms over Z/q in O~(s^tau log(2q)) bits for order s. Gcdex uses extended gcd and unit lifting modulo a divisor by setting the lift to one on the complementary prime support. For Stab(a,b,c), divide a,b,z=gcd(q,c) by their joint gcd. Choose the coefficient of the new b equal to one on the full support of the new a in the new z and zero on the coprime complement. The resulting combination is a unit modulo the new z. No factorization is needed. A kernel is obtained by scaling right Smith columns by q divided by each pivot, using q as the zero pivot. A soluble system is solved by division after transforming. To retain r generators of a wide r-row matrix, pad to a square with zero rows, take the right transform, and keep the first r columns of the original matrix times this transform. For O(n) columns this fits the square n cost. Modulus one means the trivial group throughout.

## 3. Short presentations and the quotient operation

Write G(B) = [B^-1 Z^m], identified with Z^m/B Z^m by the right side, for nonsingular B. A label is a right side. For an order d class [v/d] in G(B), choose an integer row u reduced modulo d with uv = -1 mod d. This is possible by primitivity modulo d. Integer shifts of v/d are free. Use

    Z = [ I  v/d       ]       Z^-1 = [ I+vu  -v ]
        [ u  (1+uv)/d  ]              [ -du    d ]
    B+ = diag(B,1) Z,          P = [ I+vu ; -du ].

Here and below a semicolon in a matrix stacks rows. Direct multiplication proves the inverse formula. The upper right column is integral by membership in G(B), the lower right entry by the choice of u. Subtracting u times the top block row of Z from its last row gives det B+ = det B / d. Old label classes map by P. The added label is integral, so this is onto. It kills [v/d] and the size ratio proves that its kernel is exactly that cyclic group. Later labels have orders dividing their earlier orders. Before the terminal panel only d > 2^T is removed. Thus r <= N/T <= n^b and sum log d <= N.

When a modular Smith operation on common numerators modulo q gives independent generators of orders d_i in decreasing divisibility order, take v_i by dividing each transformed column by q/d_i. The corresponding negative left row pairs to -1/d_i on its generator and zero modulo one on each other generator. Reducing this row modulo d_i preserves those later pairings because later orders divide d_i. The later generators therefore survive unchanged modulo one with an appended zero. Extend planned rows by zeros too.

### 3.1 Online shifts in quadratic time per insertion

Let R be unit upper triangular with leading I_n. At deletion j append -v_j/d_j above its diagonal, using the chosen shifts. The permanent matrix B satisfies

    B R = [ A  0 ]
          [ W  J ]

where W has rows given by the first n entries of u_j, J is lower triangular with diagonal 1/d_j. Indeed the new column cancels above the new row, and the new row on old indices is u_j R_old. We need R and its inverse bounded by 2^O(log² n).

Use a dyadic tree of size m a power of two between 2n and 4n. At every split of every prefix into blocks [L C ; 0 F], maintain max |C F^-1| <= 1 entrywise. For a new right column first settle its right part z recursively. Choose the entries c above it by integer shifts so c - C F^-1 z has max norm <= 1. A column in the left half just recurses there. This yields the condition by the block inverse formula. The identity prefix is admissible. From C=(C F^-1) F and inverse cross block -L^-1(C F^-1), both max norms are <= Kbal=m^ceil(log m) by induction on height.

Here is the precision detail for the online choices. Store the true entries and their approximations rounded to p=100 ceil(log(2m))² fractional bits. Compute F^-1 z by back substitution with the rounded inputs and unit diagonal, rounding each solved component to p fractional bits. All inputs individually have magnitude <= Kbal by the already settled splits. With epsilon=2^-p the rounded F differs in row sum norm by at most m epsilon. Since ||F^-1||_infty <= mKbal, the perturbed inverse has row sum norm <= 2mKbal by the geometric series. The computed solution has residual <= epsilon against the rounded data, so its error in max norm is <= 2mKbal(2 epsilon + m epsilon mKbal²). The same bound on each trailing solve controls intermediate lengths. Multiplying by rounded C and rounding once more gives error <= m(Kbal+1) times that bound plus m epsilon mKbal² + epsilon < 1/8. Rounding the prescribed residue too and using a nearest integer shift therefore gives the required bound of one on the true data. Each insertion uses O~(n² + n log(2d)) bit operations. In particular no exact dyadic inverse with a linearly growing denominator is computed.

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

A basic test used repeatedly is as follows. Suppose a true vector y has max norm <= C, Uy integral, and residues known modulo Q. Reconstruct under common denominator <= D and numerator bound CD, with Q a power of p greater than both 2CD² and 2m H0 CD. If a candidate y' of that size passes reconstruction, denominator, magnitude and congruence checks, then q U(y'-y), q the candidate denominator, is integral, zero modulo Q and smaller in magnitude than Q. Thus y'=y. Failure certifies order > D. The row version uses yU. More generally if the top equations are U y + V z integral for an exactly known z, the same argument applies when the candidate agrees **exactly** with z in the extra positions and q is its joint denominator, including z. In fact q V z is then integral. The difference cancels V z irrespective of its size. No dense verification product is needed.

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

## 6. One base lift for all leaves

Assume a good odd prime of O(h) bits. For the leaf phase use the permanent presentation itself, starting with U=A, m=n. No auxiliary variables or restarts are needed here. All determinants after deletion divide the preceding ones. Write V_i for the current permanent presentation after i deletions.

Let Y_i denote a representative of the current classes for **all m base labels**, scaled as in §4. Thus Y_0=Y and [Y_(i+1)] = [P_i Y_i]. These classes equal those of V_i^-1 [I_m ; 0] up to multiplication by the fixed unit X^(-t) in the fractional group. In particular V_i Y_i is integral. They generate G(V_i).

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

### 6.2 Screening a whole stream with one wide residue bank

Set D=2^T. Partition the n coordinate labels in order into leaves of width k except possibly the last. A leaf must finish with a known annihilator <= D of all its current classes. Later deletions preserve that certificate. Work left to right, using the following cache.

Take a single Q as in §4 with denominator bound D and magnitude C=2+2n+f_max D. Here f_max bounds the total number of base-D digits of the top columns of all a_j, counting the maximum digit length within each column once. The §3.1 bound gives

    f <= sum_j (2 + (log d_j + log Kbal)/T) = O~(k),

where Kbal is the quasi-polynomial bound in §3.1. Use for example f_max = 3n + ceil(N/T) + n ceil(log Kbal) with the fixed tree size of §3.1. Thus Q has O~(T) bits. Initialize the top cache for **all** n columns with Y modulo Q. In §4 apply the recurrence to R_t, using an inverse index sufficient for Q. Every short times long product splits all columns into short digits, with O~(n^(1+a)) digit columns. Its cost is O~(n^W h), including shifts and reassembly since W >= 2+a. The logarithmically many recurrence steps call the predecessor only once each.

Build a balanced binary tree of the leaves. After finishing a left subtree, deliver all its deletions to all J columns in the right subtree **before** descending right. A pair consisting of a deletion and a strictly later leaf occurs exactly once, at the lowest common ancestor. For the top part of a_j write the signed expansion

    a_j,top = sum_s D^s A_js,       max |A_js| < D.

For every target column t add, modulo Q, the product with columns A_js and rows

    [D^s z_jt] mod Q.

This represents the right correction modulo integers: D^s z_jt minus its fractional part is integral, and A_js is integral. Each term costs less than D in archimedean magnitude, regardless of d_j. Reducing the shifted scalar modulo one **before** taking a residue is essential. The stored representative need not agree as a rational number with (2). Its difference is integral, so it has the same order and the §4 test still applies. Within one leaf add the ordinary fractional corrections from (2) to uninspected or failed columns after every deletion. The chosen C covers both kinds of updates.

Here is the complete delivery charge. Splitting all columns of a_j costs O~(n N). For a digit row and one target, modular powering modulo e_j, reduction of the fractional numerator, and conversion to a residue modulo Q cost O~(N) even using the largest possible denominator. There are at most O~(nk) such entries. In one tree product of inner width f' and target width J, square blocking at min(f',J) costs

    O~(n max(f',J) min(f',J)^(tau-2) T).

Zero widths are skipped. Per tree depth sum f' = O~(k), sum J <= n, so the products cost O~(n² k^(tau-2) T) altogether. Additions and digit handling are included. In particular there is no long common modulus for a whole product.

### 6.3 Exact prefixes and geometric promotion

Inspect the next not yet successful coordinate of a leaf using its cached top. Compute the bottom exactly from (1), reducing modulo one. In each bottom position a balanced rational addition tree costs O~(N) by the sum of log e_j, so this is O~(k N) per inspection. First reject if any bottom denominator exceeds D or the running lcm exceeds D. Use the top reconstruction and joint cap of §4 with the exact bottom. False acceptance is impossible since the top n by n presentation block remains A. On success retain the **exact reduced full vector** in the successful prefix, including the bottom. Its order can only fall. On failure obtain a seed by §6.1 at doubled budgets.

Accumulate an element of order equal to the lcm of the successful prefix, stopping at its first crossing of D. To merge orders d,f with g=gcd(d,f), let q=lcm(d,f). Use the CRT idempotent on the full part of q supported on d/g to take the first vector there and the second on the complement. This takes the larger order at each prime. Before stopping q <= D². A crossing gives a seed, and a complete prefix without crossing certifies the leaf.

Suppose the current candidate has exact order d > 2^T. Choose u by Bezout on its numerator as in §3. Run the row oracle with initial bit budget 2 ceil(log d). Its order e is divisible by d because the row pairs to -1/d on the candidate and the base labels generate the group.

If the initial test succeeds, accept this candidate and store z of order e, with log e <= 2 ceil(log d). Use the shift of §3.1 for the border. If the test fails, double the row bit budget until the exact row is known. Its primitive numerators give, by a balanced gcd, an integer label c with entries reduced modulo e pairing to 1/e. The column oracle starting at ceil(log e) and doubling yields a new candidate of order d' divisible by e. Hence log d' > 2 log d. Repeat with this candidate. This proof includes the case where the promoted label is outside the leaf. A quotient anywhere preserves all earlier certificates.

Orders divide the current determinant magnitude, so all loops terminate. In each doubling search the total bit budgets are bounded by a constant times the final successful length plus the initial one. The promotion lengths grow geometrically until the accepted d. Thus all adaptive vector budgets sum to O(N) up to rounding and logs, with O~(n^b) attempts. Stored e_j have the promised bound. In particular no full solve is blindly charged to every failure.

On every deletion, update each successful prefix vector x at label t by

    [ [x ; 0] + a_j z_jt ].

Its order still divides its former order, so its reduced entries have at most T+1 denominator bits. Retain the successful prefix even when its lcm crossed D. Restart the lcm scan, resuming expensive bottom inspections only at the first uninspected or failed column. A promoted label outside this leaf may leave the prefix lcm unchanged, but each such attempt still deletes an order > D.

There are at most n+k expensive inspections, since success is permanent and every failure causes a deletion. Thus fresh bottom work is O~(n k N), and fresh top reconstruction O~(n² T). The entire lcm scan is O~(nkT) per leaf or retry, by incremental accumulation rather than recomputing after each successful inspection. This costs O~(n² T + n k N) in total. The successful-prefix and outstanding top updates cost O~(n k (T+log d_j+log e_j)) per deletion, summing to O~(n k N). In particular one never rescans k old labels with full-length bottom denominators on each retry. Scalar terms of §6.1 sum to O~(n k N) and the vector calls to O~(n^(v+b) h). All preterminal borders together obey §3.1.

## 7. Delayed actions, top sections and the terminal panel

### 7.1 Bounded-width extraction

Here Q denotes the rationals. Let a subgroup of (Q/Z)^m be specified by J columns over a common denominator q of O(T) bits, m=O(n), J<=n. A top-s section consists of independent cyclic generators with the s largest invariant factors (or the whole group if fewer). It splits: for a prime p, an element of maximum p-power order has a unit coordinate on a cyclic factor of that same order in the primary decomposition. Replacing the cyclic basis vector there by this element is invertible by solving for the old vector. Quotient by it. The remaining independent generators still have the largest remaining orders, and induction gives a complement by taking the preimage in the other coordinates of the chosen complementary factors. More explicitly, in the new coordinates the subgroup contains the whole replaced axis, hence equals that axis plus its projection onto the other axes. Reassemble prime by prime. Primes are used only for the proof.

If G=G1+G2, taking a top-s section of each and summing preserves the top s orders of G. For any p and t>=1 the dimension of (p^(t-1) G)[p] counts the cyclic orders divisible by p^t and is monotone under inclusion. If either summand has count at least s, its section already supplies s. Otherwise in the primary parts all discarded cyclic factors are killed by p^(t-1), so the p-primary images under that multiplication coincide for the sum of sections and the full sum. This proves equality of all counts truncated at s, without disjointness assumptions.

In a balanced column tree retain just these sections. On <=2s input vectors take modular Smith of the numerator matrix modulo q, returning generators and the negative pairing rows of §3. These rows concern the actual final generators, with no need to propagate earlier pairings. For width j<=m use padded square Smith on consecutive blocks of j rows, undo each column transform and retain the j active rows. Pair and compress again, tracking the left selectors: multiply the new j by 2j selector into the old ones in blocks of j columns. Discarded rows were zero after invertible operations. Final square Smith and the original numerator matrix times the final column transform give the required rows and vectors in O~(n j^(tau-1) T). For j>m pad by zero rows to j (here j<=n). Empty groups and q=1 are trivial. The widths entering merges at each depth sum to at most J. Hence the full extraction costs

    O~(n J s^(tau-2) T).

### 7.2 One wide computation per level

Join certified children with annihilators x,y at q=lcm(x,y) <= 2^(2T). Process the nodes of one level sequentially and carry an unpaired child unchanged. At the beginning of the level, expand the permanent matrix as in §3.2 and use §4 and the wide bank of §6.2 to recover the fractional columns of all original labels, projecting back to permanent coordinates. The denominator bound D² suffices because the child certificates are valid. The common scaling unit of §4 is harmless, or restore each column by multiplying by the scale modulo its order. Cost per level O~(n^W h).

For a node of width J, earlier deletions on this level must be applied before extraction. Let t<=k count them. Pad the level-start columns by t zero rows and put them over q with integer numerator matrix Y0. Stack the preceding pairing rows u_i padded with trailing zeros into U0. Put the shifted deletion columns a_i, also padded, into V0. Compute over Z/q

    (I - strictLower(U0 V0)) Z = U0 Y0,
    Ycurrent = Y0 + V0 Z.

Indeed row i of Z is u_i applied to the vector after all preceding corrections. Induction gives exactly the successive quotient maps of §3. This triangular solve has unit diagonal even for composite q. It never uses the orders of these characters on the full group. Every earlier deletion on this level had order <=D², so all action entries have O~(T) bits. Products and triangular solution cost O~(n max(k,J) k^(tau-2) T) by padding the inner dimensions, blocking and recursively halving the triangular solve. This includes computing U0 V0 afresh. With O(ceil(n/k)) nodes and summed widths <= n the total fits O~(n² k^(tau-2) T).

Apply §7.1 to this actual node with s=k+1. There are at most k orders >D by Hadamard, so all such orders and the largest survivor (one if absent) are known. Delete all large cyclic generators in descending divisibility order by §3. Earlier shifts leave each later generator unchanged modulo one with an appended zero. The node loses precisely that direct summand, since the total kernel has the same order. Its largest surviving order certifies it. Later deletions preserve the certificate. This proves the induction to a root annihilator q<=D and costs O~(n² k^(tau-2) T) for all extractions per level, in addition to the wide bank and already charged borders.

### 7.3 Lowering the threshold without more online borders

At the root all original labels still generate. Recover them once more as in §7.2, and use §7.1 with s=K+1, denominator q and threshold 2^L. Again all orders above that threshold and the largest survivor M are known, since their number is at most N/L <= K. Cost O~(n^W h + n² K^(tau-2) T). The full low-modulus operations from now on use only O(L) bits.

Use these deletions as a single terminal panel. If B is the pre-panel presentation and the generators are reduced columns g_i=v_i/d_i, take the simultaneous right upper columns g_i in the borders, append zeros on other new coordinates, and use the pairing rows from §3 padded by zeros. Sequentially the later g_i are valid as written and the determinant is divided by the product of their orders. For the relation data in §8 append columns -g_i above an identity tail in R. No further online shifts, bottom products or matrix rebuilds are required. The only new border entries needed are the top n rows of B times the columns v_i divided by d_i. Those rows are short by §3.1. The sum of log d_i is at most N, so digit splitting gives O~(n^tau h) and the new top entries are short by reduction of the g_i. In particular the terminal panel may have more than k columns.

For the determinant, compute the order of the pre-panel cokernel modulo M by modular Smith of the expanded pre-panel presentation. The terminal cyclic factors split from this group, and the complement is killed by M. Thus the complement has order

    |G(B)/M G(B)| / product_terminal gcd(d_i,M).

Multiply by all deleted orders, both preterminal and terminal, to get |det A|. For M=1 the quotient is trivial. Reduction of A modulo the good odd prime resolves the sign. This completes the supplied-prime determinant algorithm independently of any recursive calls. Section 5 supplies the general determinant.

## 8. A compressed presentation for the large factors

Here B includes the conceptual terminal panel, and r counts all deletions. For now assume any multiple M of the final annihilator with log M = O(L). Write V for the final top right block of B. Define D = diag(d_j) and split the last r columns of R D in the following dimensionally explicit sense:

    [ F ; Rrel ] = R[:,n+1:n+r] D,         A F + V Rrel = 0.

F and Rrel are integral. Rrel is upper triangular with diagonal d_j. Each column j of this stack has O(log(2d_j)+log²(2n)) bits per entry. Let G = G(A) in label coordinates, and let phi(w) be the class of Vw.

**Relation lemma.** The image of phi has order product d_j and its full relation lattice is Rrel Z^r. Indeed projection to the first n rows maps the cokernel of B onto Z^n/(A Z^n + V Z^r). It is injective because every bottom coordinate label is integral in B^-1, and top relations lift using the corresponding columns of B. Hence the image order is |det A|/|det B|. The identity above supplies relations of this same index. It follows also that MG is contained in the image.

Compute the lattice

    Lambda = {w in Z^r : Vw = Az mod M for some z}.

This is phi^-1(MG), contains M Z^r and Rrel Z^r, and is generated modulo M by projection of the kernel of [V,-A]. Use §2 on this kernel to keep r generating columns. Compute an upper triangular column Hermite basis H of Lambda. Then

    MG is isomorphic to Z^r / S Z^r,       S = H^-1 Rrel,

by the map y -> phi(Hy). The matrix S is integral. This is a relation presentation for MG even when none of the deletions split. For r=0 take MG trivial. For M=1 use H=I.

### 8.1 Constructing a small S

Here are details to avoid a hidden coefficient explosion in triangular division. From the r generating columns modulo M one can compute H in O~(r³ L). Work from the last row up. At each step take that row's gcd with M and use invertible two-column extended gcd transforms and unit normalization modulo M to put the gcd g in one column and zeros in all others. Use a zero column and g=M if the row is zero. Lift that pivot to integer last entry g, upper entries in [0,M). The remaining lattice in the preceding coordinates is generated modulo M by the other columns and (M/g) times the pivot's upper part. Indeed any combination zero in the last coordinate modulo M uses a multiple of M/g of the pivot, and M times every coordinate is available. Thus the active width stays <= r. Recurse. Reduce the upper part of each pivot against the earlier basis from bottom to top to put entries in row i in [0,Hii). To bound reduction arithmetic one may during this reduction keep unprocessed coordinates modulo M, since their M multiples are available. This proves the claimed cost and the normalized matrix diag(Hii)^-1 H is unit upper triangular with entries bounded by one.

Replace H by another basis such that this normalized matrix and its inverse are bounded by 2^O(log² n). Apply §3.1 to its columns left to right with one modification. At row i of a new normalized column, after all lower entries have been settled, a multiple of the earlier finalized column i effects any required integer shift while leaving those lower entries unchanged. The recursive prescription of §3.1 works bottom to top, since at a split the target C F^-1 z is already known before processing the upper rows. These shifts are exact integer column operations on H. Intermediate coefficients are short: the multiples chosen on a trailing interval solve a triangular system with the earlier normalized principal block there and right side the difference between original and finalized trailing entries. Its inverse is a subblock of the earlier inverse, bounded as in §3.1. Thus the multiples and intermediate normalized entries are bounded by 2^O(log² n). Use exact H entries with p-bit rounded normalized values for shift decisions. The cost fits O~(r³ L).

Now H^-1 is bounded by the same quasi-polynomial since H is the product of its diagonal and the balanced normalized matrix. Therefore column j of S has length O(log(2d_j)+log²(2n)). Solve H S = Rrel by exact back substitution. The length of intermediate products in column j is O~(L+log d_j), so the total scalar cost is O~(r²(N+rL)) = O~(r² N). The balancing was applied to the basis of Lambda only. The relation columns Rrel are unchanged.

### 8.2 Recursion and actual generators

For r>0 compute a reduced massager for S recursively after §3.2 column expansion at length O~(N/r). Drop added unit factors and project the fractional generators. This is a call of order O(r). Below a fixed absolute cutoff use ordinary fixed-dimension integer elimination or the following explicit base case. Compute the determinant by expansion, take Smith over its absolute value on the original matrix with transformations, and use the kernel columns divided by that modulus for fractional generators. Their cyclic orders are the Smith factors since the modulus annihilates the group. For determinant one use unit factors. Fixed-dimension costs are O~(h).

Write these generators as x_i = p_i/t_i in G(S), ignoring units. Their images in G(A) in fractional coordinates are exactly

    g_i = [A^-1 V H S x_i] = [-F x_i].

Indeed S x_i is integral, H S=Rrel and A F=-V Rrel. Consequently g_i are independent generators of MG of orders t_i, with no long integral labels needed. Use the bucket product in §8.3 for these columns.

The square Smith list alone now follows by multiplying the ascending lists of G/MG and MG, each padded on the left by ones to n. In a cyclic decomposition these replace each true order s by gcd(s,M) and s/gcd(s,M) respectively, both preserving divisibility. G/MG is obtained by modular Smith of A modulo M.

### 8.3 Products with nested output moduli

Suppose an n by r integer matrix has per-column bit bounds with sum O~(N), and the right operand has r rows and O(n) columns with column j reduced modulo t_j. Assume a divisibility chain and sum log(2t_j)=O~(N). Compute the product columnwise modulo t_j in O~(n^tau h).

Group the right columns by dyadic bit lengths w starting at h (including all smaller ones). Within a group the largest modulus is a multiple of all the others. First reduce the entire left operand modulo that modulus at cost O~(n N) per group: test entry lengths before division, so short entries need not be padded. Signed representatives are fine. Within this reduced left operand bucket columns by their actual maximum length u, again dyadic starting at h. Thus u<=w, up to a constant, and a bucket has O~(N/u) columns. Round actual lengths to the next bucket after reducing, copying a signed short input unchanged if it already fits. Split the corresponding right submatrix into u-bit digit columns. Its width is O~(N/u), since the group contains O~(N/w) columns. Using squares of side O(N/u) with polylogarithmic padding or tiling gives

    O~(n (N/u)^(tau-1) u) <= O~(n^tau h).

Take h as the first bucket even for the short signed entries. Digit reassembly, accumulation and modular reduction take O~(n N) per bucket. This proves the claimed bound and applies to F in §8.2.

## 9. Massager and inverse maps

Run the supplied-prime construction through §7 on A and A^T and take M to be the lcm of both residual annihilators. It has at most 2L bits up to rounding. Apply §8 on both sides. The dual group G* in label coordinates is Z^n/A^T Z^n, paired with G by (c,b) -> [c^T A^-1 b]. The two groups have the same order, and vanishing against every label forces an integral inverse image, so the pairing is perfect.

### 9.1 Lift only at each generator's own precision

Use each reduced g_i in [0,1)^n. Compute its short integral label y_i=A g_i by digit products, using sum log t_i <= N. Since its class belongs to MG, solve A z_i = y_i mod M simultaneously by §2, choose residues, and put b_i=(y_i-A z_i)/M. These are short, with entries bounded by 2nH. Their classes satisfy M [A^-1 b_i]=g_i. Compute [A^-1 b_i] by §4 using budget ceil(log(M t_i))+1, applying bounded Y to b_i and multiplying back by X^t modulo the reconstructed denominator. For the magnitude in reconstruction use 2n max(1,max |b_i|). The sum of the budgets including input lengths is O~(N+rL)=O~(N). Group the independent calls by dyadic precision, including a floor of h, to get O~(n) digits per group and total cost O~(n^tau h).

Project each lift by a CRT idempotent on modulus M t_i onto prime support of t_i. This fixes its M multiple. Write the resulting fractional generator as x_i of order h_i. For every p dividing t_i its valuation of order is v_p(t_i)+v_p(M), and there are no other primes. Thus h_i is t_i times the full part of M supported on t_i. The x_i generate a direct sum J: at every prime the order-p elements of the cyclic factors are unit multiples of the corresponding independent order-p elements of the g_i. A nonzero kernel would have an element of prime order. We have MJ=MG and G=J+G[M]. The identical construction on the other side gives J* in G*. The orders h_i match. Both lists have total length O~(N) by independence. Their integral labels A x_i and A^T x_i* are short after reducing fractions, and obtained by digit products.

### 9.2 Perfect high and low pairings

The restriction J* by J is perfect. For any prime p and any order-p element in J, its p-primary cyclic constituents all have exponent strictly larger than v_p(M). Hence it belongs to MG and pairs trivially with G*[M]. If it also annihilates J*, it annihilates G*=J*+G*[M], a contradiction for a nonzero element. This excludes every nonzero kernel and the orders coincide. The same proof applies with sides interchanged. Consequently

    G = J direct sum K,        K = annihilator of J*,
    G* = J* direct sum K*,     K* = annihilator of J.

Both K and K* are killed by M since multiplication by M lands in J or J* and preserves the annihilation conditions. They pair perfectly. To find K compute the modular kernel of the stack of A and the transposed integral labels of J* modulo M, mapping z to [z/M]. Take the independent cyclic kernel generators from Smith. Do the transpose version for K*. There are no costly high-coordinate computations on an n by n long matrix.

For either perfect pairing, let the primal generators have orders d_j and dual ones d'_i. Form the square table P_ij of pairings by dotting a dual integral label with a primal fraction, using a common modulus q equal to the largest order in that part. The orders of each independent list are in divisibility order (for the high list this follows from t_i | t_(i+1)). Compute coefficients C over Z/q satisfying

    C (q P) = diag(q/d_j) mod q.

Solubility follows from perfectness, and §2 computes them. For the low part all tables and products cost O~(n^tau L) by multiplication modulo M, using q=M instead if convenient. For the high part there are at most r0 = O(n^c) generators. First compute each pairing column modulo its own d_j, then scale to q. The short label matrix multiplies all primal numerators in one digit bank of width O~(n), costing O~(n^tau h). Scaling costs O~(r0² N). The small square solve costs O~(r0^tau N), exponent 1+c tau.

The jth resulting dual character has order d_j, so d'_i divides d_j C_ji for every i by independence of the dual list. If the reduced dual fractions have integer numerators p'_i over d'_i, the desired coordinate row on all original labels is

    sum_i (d_j C_ji / d'_i) (p'_i)^T mod d_j.

Compute each scalar coefficient first and reduce it modulo d_j. This costs O~(r0² N). Apply §8.3 to the dual numerator columns times the transpose of these reduced coefficients, with output moduli d_j. This avoids an n r0 N charge. In the low part one can simply multiply C by the dual numerator rows over the common M, then divide row j by M/d_j and reduce modulo d_j. This uses square products at precision O(L). The two tables act independently since the cross pairings vanish.

Sort all cyclic orders into divisibility order using gcd and lcm comparators in a bitonic network padded to a power of two by units. For a pair d,f exchange the primary components supported on d/gcd(d,f) by CRT modulo lcm(d,f) on the fractional generators and the **integer coordinate values**. Each valuation is sorted and the maps stay inverse. The cost per level is O~(n(N+n)) by preservation of the order product. Drop extra units or pad to n. Taking reduced numerators P_j over the sorted s_j gives a massager: A P_j vanishes modulo s_j, and integer rows pairing to delta_ij/s_j exist. For the latter, each sorted coordinate character into Q/Z is represented on fractional vectors by an integer row, since on labels it has the form L_i/s_i and vanishes on A Z^n, so L_i A /s_i is integral. Thus the rows give the massager left congruences as well. The short integral labels A P_j/s_j and integer coordinate rows are the claimed quotient maps.

### 9.3 Cost audit

The following exponents omit the common factor h. The verifier checks the strict inequalities by rational arithmetic.

    operation                                  bound                 primary     older
    wide residue banks                         W                     2.5887      2.659
    adaptive vector calls and short products    v+b                   2.5887      2.6595
    scalar borders, delivery and inspections    2+b                   2.5886      2.658
    delivery products and joins                 2+a+b(tau-2)          <2.559      <2.587
    final top section                           2+a+c(tau-2)          <2.579      <2.604
    low Smith, low solves and low tables        tau+l                 2.5801      2.669
    small pairing solve                         1+c tau               <2.508      <2.668
    triangular Hermite and scalar tables        3c+l = 1+2c           2.340       2.406
    high nested products and lift banks         tau                   2.2501      2.372

All preterminal deletions together have count <= k. Including the terminal panel r<=K by the same product bound at threshold L. Consequently rL=O(N). The determinant procedure has no recursive massager calls. Each massager computation needs at most two recursive ones, each on m=O(r) rows with m times its height O(N polylog(2n)). Indeed the explicit column bound of §8.1 sums to O(N+r log²(2n)), and digit expansion uses that sum divided by r up to rounding and logarithms. For either target e, the recursive charge before logarithms has exponent 1+c(e-1)<e. Child log heights are O(log(2nh)), so by increasing the fixed cutoff the sum of child budgets including fixed powers of these logs is below half the induction budget. The remaining work above closes the induction. Singular inputs stop at §5.

For the Hermite corollary use [Labahn and Storjohann, §§4 to 8, Lemmas 45 to 47](https://arxiv.org/html/2605.07784v1#S8) as in the starting draft. Replace square massager calls in the full-index HermiteBasis reduction by the procedure above, using §3.2 on inputs of total column length D to get O~(m^e (D/m+log(2m))) cost at width m. The remaining deterministic work is O~(n^tau h) with fast integer arithmetic. Widths halve and node log determinants sum to at most N per level. The two Hermite inputs per node have length sums O(m+node log determinant) by their column inequalities. Hence the substituted work per level is O~(m^(e-1) (N+n log(2n))). Transpose for the other convention. This corollary inherits the external reduction, and no singular normal form is asserted.

### 9.4 What remains open

Using only the newer square exponent in the W1 ledger, the two main terms balance near 2.625. Here the dominant estimates are instead

    3-a,        2+a+1/(4+4a).

The first pays for sequential work after promotion, the second for materializing the base residue bank. Equating them gives a=(sqrt(7)-1)/4. The table takes a nearby rational with strict slack. More precisely for every fixed epsilon>0 the same argument gives exponent (13-sqrt(7))/4 + epsilon. To see this, hold l=.33 fixed. At the balancing point, lying between .4114378 and .4114379, the other costs with tau=2.2501 are strictly below 2.581 except for the scalar charge 3-a itself. Choose rational a sufficiently close and take v and W strictly above their respective bounds by sufficiently small fixed amounts. Continuity gives the claim, with constants dependent on epsilon. There is no claim of a soft-O bound at the limiting exponent itself. Improving these estimates to 2.55 would require changing at least one of the charges or the multiplication primitive. This is a tradeoff in the analysis, not a lower bound on algorithms. In particular there is no deterministic matrix multiplication time conclusion for the largest factor.

## 10. Replay

Run python3 -IB verify.py from this directory. The standard-library checker adapts the W1 elementary arithmetic to the new stream and joins. It uses exact rational oracles for comparison, Euclidean Smith with transforms in place of fast ring Smith, small forced thresholds and a fixed sequence of fixtures. For finite top-section checks it may use the actual determinant as a smaller bit bound, and it compares even the discarded tails against direct Smith. The full determinant is never required to choose the theoretical width caps.

The replay covers every two by two matrix with entries in [-2,2], zeros, negative determinants, high prime powers, composite overlaps, a nonsplit cyclic-four quotient, promoted labels, multi-digit corrections, a nonzero strict triangular interaction, paired coordinate maps and skew triangular normalization. It checks the core algebra rather than implementing the asymptotically fast primitives, the external Hermite reduction or the recursive running time. Both optimization flags must fail.

The enabled replay on 27 December passed 846 Smith and map comparisons, 833 fixed-prime list checks, 129 singular two by two inputs, 5,330 cached decisions, 489 shifted products, 108 truncations, 44 bucket products and 8 modular wide recurrences. A six-dimensional example couples the first two pairs of labels in a three-node join level and exercises a nonzero strict triangular interaction. Sixteen checks had a nontrivial common factor between a terminal order and the residual modulus. Both -O and -OO exited nonzero.
