# Deterministic subcubic integer Smith form by quotienting batches

Research draft, 26 December 2026. All logarithms are binary. The result below is a proposed proof, with its external algorithmic inputs identified explicitly. It has not been independently refereed.

## 1. Statement and comparison

Let A be a nonsingular integer matrix of order n, H=max(1,max |Aij|),
h=ceil(log(2nH)), N=nh. Fix an available square matrix multiplication exponent
2 < τ < 5/2 over the rationals, using a fixed recursive bilinear scheme.
Soft O hides polylogarithms in n and h. An exponent strictly above the infimum suffices.

**Theorem.** Deterministically in soft O(n^(τ+1/2) h) bit operations one can compute

* the integer Smith factors 1 ≤ s1 | ... | sn, the signed determinant and a prime avoiding it,
* a reduced Smith massager P, the integral matrix Y=A P S^(-1), and L with row i reduced modulo si, where S=diag(si). The maps Y and L are mutually inverse between Z^n/S Z^n and Z^n/A Z^n, in that order.

There is also a **corollary** for square row or column Hermite form with the same bound, using the HermiteBasis preprint reduction specified in §9. The proof of the main theorem does not use this reduction. For example τ=2.373 gives exponent 2.873 by [Le Gall](https://arxiv.org/abs/1401.7714). The bound has an extra factor sqrt(n) compared with matrix multiplication at the same τ. No full unimodular multipliers are claimed.

**Literature checked.** [Labahn and Storjohann, May 2026, §11](https://arxiv.org/html/2605.07784v1#S11) ask for deterministic matrix multiplication time even for the largest Smith factor. [Birmpilis, Labahn and Storjohann](https://arxiv.org/abs/2111.09949) achieve that scale for Smith form with multipliers using Las Vegas randomization. The [August 2026 determinant paper](https://arxiv.org/abs/2608.21932) gives a deterministic rectangular multiplication bound. The closer comparator is Jianwei Li's [Hexagon preprint of December 25](https://hexagonmath.org/pdf/2612.07964v1), Theorem 8 and Lemma 12. Its cubic fractional inverse algorithm already implies cubic Smith factors. Indeed the successive moduli in its image-order elimination are the successive largest orders, as the unit pivot splits a cyclic factor of full current exponent. Thus an improvement over just the older soft O(n^(τ+1) h) bound would be inconclusive. The literature search found no prior subcubic bound for this problem. This is a comparison with located sources, not a proof of priority. The Li paper is a Hexagon preprint, with an identifier local to that service. None of its main theorems are assumed here.

The bounded lift and the bordered prime search below are adapted from Li §§3.1, 3.5; the straight-line double-plus-one lift originates in [Pauderis and Storjohann, ISSAC 2012, §3 and Corollary 6](https://cs.uwaterloo.ca/~astorjoh/issac12unicert.pdf) and is used in [Birmpilis, Labahn and Storjohann, §3.2, Lemma 15](https://arxiv.org/pdf/2111.09949v2) and Li §3.1. The integral block enlargement is related to the [2020 massager construction](https://cs.uwaterloo.ca/~glabahn/Papers/issac-2020.pdf) and the sibling polynomial construction in [deterministic-polynomial-smith-and-compact-quotient-maps](../deterministic-polynomial-smith-and-compact-quotient-maps/PROOF.md). Here arbitrary large cyclic subgroups are allowed, even nonsplit ones. The crucial changes are to rebuild a small presentation, query only batches of original right sides, join certificates of bounded exponent in a tree, and recover the lost extension information by two thin matrices. No explicit dense inverse at full precision is used.

## 2. Arithmetic inputs and modular linear algebra

We use standard deterministic fast integer multiplication, division, extended gcd and stopped extended Euclid on w-bit inputs in soft O(w). In particular rational reconstruction from a residue modulo P with bounds |numerator| ≤ a, 1 ≤ denominator ≤ b, denominator coprime to P and 2ab < P takes soft O(log P) for bounds of that bit size. The reduced fraction is unique by cross multiplication. Equivalently for residue y the candidate has numerator yq-kP and |y/P-k/q| < 1/(2q²), so the reduced k/q is a continued-fraction convergent. One can stop at the last convergent with denominator ≤ b, since the next denominator is > P/(2a) when such a candidate exists (use the consecutive convergents error bound 1/(q(q+q_next))). Check all bounds and congruences, handling an exact convergent directly. We also use the classical Smith structure theorem over Z, elementary CRT, prime counting and deterministic field elimination in matrix multiplication time.

The established modular linear algebra input is [Storjohann's thesis, Lemma 7.14 and Corollary 7.15](https://cs.uwaterloo.ca/~astorjoh/diss2up.pdf). For a square of order k over Z/q, one can compute Smith diagonal and invertible left and right transforms using soft O(k^τ) arithmetic, Gcdex and Stab operations. Use positive divisors of q, with q representing zero. The bit bound is soft O(k^τ log(2q)). Indeed a fixed rational multiplication scheme can be run on integer representatives with denominators cleared recursively, increasing lengths by O(log k) bits, then reducing the exact product. This avoids any assumption that constants are invertible modulo q. The elementary gcd transformations use integer extended gcd followed by unit normalization. To lift a unit modulo a divisor v to a unit modulo q impose residue 1 on the largest factor of q coprime to v. For Stab(a,b,c) use modulus z=gcd(c,q), divide a,b,z by their joint gcd and call the results a',b',z'. For z'>1 set f=gcd(z',(a')^ceil(log z')) using modular powering. Choose t=1 mod f and 0 mod z'/f. Then a'+tb' is a unit modulo z' by checking each prime. The modulus-one case is vacuous. The same full-support gcd trick implements every prime-support split below. No prime factorization is needed.

For a k-by-l tall matrix, k≥l, we use only a square l-by-l right transform and the l active rows of the left transform, at soft O(k l^(τ-1) log(2q)). Group l-row blocks in a binary tree. At each join reduce the stacked 2l rows by padded square Smith, retaining l rows and undoing the column operations on these rows. There are at most l nonzero diagonal entries, as the image is generated by l elements and the nonunit orders form a divisibility chain. Equivalently one can work with 2l columns padded by zeros and restrict back after undoing. Each join is an invertible row operation followed by dropping zeros. The product of the selected rows with prior selectors costs soft O(k' l^(τ-1)) ring operations at a node on k' input rows, by blocking. Finish with square Smith. Zero padding at the bottom may be retained formally. Transposition gives the corresponding wide operation. In particular we can compress a wide matrix W to l generating columns W V, with V having l columns and the original column span preserved.

We will also need to extend prescribed characters on a subgroup of (Z/q)^k. Given a tall matrix C and a small matrix R with ker C contained in ker R modulo q, solve U C=R. In transformed coordinates L C V=diag(d_i) with trailing zero rows, each column i of R V is divisible by d_i since (q/d_i)e_i is in the diagonal kernel. Divide by d_i and multiply by the active rows of L. If R has at most l rows this has the same tall cost. The statement includes the case d_i=q. Independently, the same proof shows that any character into Q/Z on a finite subgroup of (Q/Z)^k is given there by an integer row, by taking a common denominator q.

## 3. Short presentations and exact batch queries

A presentation B has n original rows and columns and r extra ones. Its top left is A. Its top right columns have individual bit bounds c_j, and its bottom rows across all columns have bounds b_i. Assume r=O(sqrt(n)) and
    sum c_j + sum b_i = O(N).
We use a small square U of order O(n) with entries of O(h) bits, determinant ±det B and (U^(-1)) on the old rows and columns exactly B^(-1). For each long top-right column introduce successive variables x_t=β x_(t-1), starting with its original variable and β=2^h, and use signed base-β digits times those variables in the top equations only. Leave the bottom equations unchanged. For each long bottom row f=sum β^t f_t introduce variables for the Horner tails z_t=f_t x+β z_(t+1) starting from zero beyond the last digit, writing the old equation as f_0 x+β z_1. Both systems of added equations have unit triangular auxiliary blocks up to sign. Elimination proves the assertions and the dimension follows from the length sums. For an original right side padded by zeros, the added coordinates are integral combinations of the old solution. Thus the order modulo one of a solution is unchanged. The same construction for all rows alone or all columns alone works with a bound on their total bitlength.

Suppose p is an odd prime of O(h) bits avoiding det A and det B. For a batch of at most k=ceil(sqrt(n)) old coordinate right sides and w=O(kh), the total cost is soft O(n^τ h) bit operations for the whole batch. For each column independently we either

* return the exact class of B^(-1)e_j modulo one, of order ≤ 2^w, or
* certify order > 2^w.

A single exact solve, on either side, with a vector of O(N)-bit entries also costs soft O(n^τ h). All constants in O(N) can be fixed in advance.

Here are details. Write m=dim U and choose h0=O(h) at least log(2m max(1,||U||_max)), rounded up. Let X be the first power of p ≥ 2^(4h0). Compute D1=ctr_X(U^(-1)) by field inversion and Newton iteration V ← V(2I-UV) modulo successively doubled powers, and R1=(I-U D1)/X. The symbol ctr takes centered representatives. For t=1,3,7,... form

    C_t = ctr_X(D1 R_t²)
    R_(2t+1) = (R_t² - U C_t)/X
    D_(2t+1) = D_t (I+X^t R_t) + X^(2t) C_t.

The D matrices beyond D1 are implicit. Substitution gives U D_t=I-X^t R_t. Writing H0=max(1,||U||_max), induction gives ||R_t||_max ≤ m H0 and ||D_t||_max ≤ X^t. For the next R use m(mH0)²/X+mH0/2 ≤ mH0, and for D divided by X^(2t+1) use X^(-t-1)+m²H0/X+1/2 ≤ 1. The initial inequalities follow by centering. Stop at t=O(n) with t log X sufficiently large compared with N and m h0. By minors, det U and all cofactors have O(N) bits. Hence

    F=U^(-1) R_t = (U^(-1)-D_t)/X^t,    ||F||_max ≤ 2.

In Q/Z, X^t [F]=[U^(-1)]. Each column order is preserved because all denominators divide |det U|. For a single exact solve evaluate D_t v mod X^t or v^T D_t mod X^t and reconstruct, taking t log X larger than the sum of the numerator and denominator bit bounds plus two. For a batch, take the least index a of the same sequence with X^a > 4·2^(2w). Evaluate D_a times the selected columns of R_t modulo X^a, giving the selected F residues. We may extend the lift if needed. At each recursion the expression for D uses its predecessor only once. The full working modulus is retained throughout. Multiplications are by stored short matrices on O(n) digits total per vector bank row, since k·O(kh)/h=O(n) for a batch, or O(N/h)=O(n) for a single vector. Splitting digits into columns or rows and recombining with balanced additions gives the stated cost over O(log n) levels, including initialization.

Reconstruct F entries with bounds 2·2^w and 2^w. Reject immediately if a reconstruction fails or the running column lcm exceeds 2^w. Each lcm update then handles at most O(w) bits. Otherwise clear each column denominator and check U F_j=(R_t)_j exactly, with the same digit multiplication bound. If a column truly has order at most 2^w, it must pass. Any candidate passing the equality is exact. Multiply accepted fractions by X^t modulo their column denominators and project onto old variables. Compute the scalar power by modular powering per column. For a known common exponent bound, all batches therefore succeed. In particular the cost for n columns of w=O(kh) bits is soft O(k n^τ h), including any needed linearization. This argument uses the order of each *original* coordinate class, even though R_t changes on rebuilding.

## 4. Removing arbitrary cyclic subgroups

Write G(B)=[B^(-1) Z^(n+r)] in (Q/Z)^(n+r), brackets meaning reduction modulo integers. This finite group has order |det B| and is isomorphic to the column cokernel by b ↦ [B^(-1)b]. Suppose [v/d] in G(B) has exact order d>1, with 0≤v_i<d. Then gcd(d,v_1,...)=1. Find a row u with u v ≡ -1 mod d, reduced modulo d, by a balanced gcd tree. Define

    Z = [ I   v/d          ]      Z^(-1) = [ I+vu   -v ]
        [ u   (1+uv)/d     ]               [ -du     d ]
    B_new = diag(B,1) Z.

This is integral since Bv/d is integral. Its determinant is det B/d. The map [x] ↦ [Z^(-1)(x,0)] from G(B) onto G(B_new) kills [v/d]. Surjectivity follows because the last right side maps to an integral column. By sizes the kernel is exactly the cyclic subgroup generated by [v/d]. All original right sides retain their labels and each order can only decrease by divisibility. All extra right sides have integral inverse columns, by induction. No splitting hypothesis enters.

For multiple independent cyclic generators selected by a modular Smith computation over q, write their numerators with their own denominators d_i. If L C V is diagonal for the original common numerators C, the transformed generators are columns of C V divided by q modulo one. A diagonal entry q/d_i gives order d_i and all entries of the column are divisible by q/d_i modulo q, by invertibility. The corresponding negative row of L pairs to -1/d_i on that generator and to zero modulo one on each other. Remove in decreasing divisibility order. Reducing the row modulo d_i preserves those pairings on all later generators. The inverse formula above leaves each later generator unchanged modulo one with an appended zero. Extend its planned row by zeros as well. This implements the entire list without repeated large modular Smith calls.

Fix T=k h and remove only orders >2^T. By Hadamard, |det A|≤2^N, hence r≤N/T≤k and sum log d_i≤N over the run. A new column in any old row has magnitude at most (n+r) times the previous row maximum. A newly created row has maximum ≤(n+r+1)d_i. Thus top added column j has bit bound O(h+j log(2n)), and bottom row i has bound O(log d_i+k log(2n)). Their sums are O(N), as required in §3. Also p remains good.

To form Bv/d exactly, the A block times the long vector costs soft O(n^τ h) by digit expansion. On all other entries use ordinary scalar products. At step j the top extra columns and the bottom rows together cost soft O(n N+n k log d_j) by the length sums, charging both operands of each scalar product. This includes balanced additions and exact divisions. The total is soft O(k n^τ h), since n k N=O(n^(5/2) h). Reading or rebuilding the presentation costs soft O(n N) per step. No multiplication of n² full-precision inverse entries occurs.

## 5. Certifying a bounded residual exponent

Initially B=A. The label set is the n original right sides. Use consecutive blocks of k labels except possibly the last, to ensure only O(k) leaves. For a node J let G_J be the subgroup generated by its current inverse columns modulo one. For q=1 treat every group over that modulus as trivial and skip its modular computations. A completed node stores a number ≤2^T annihilating G_J. This certificate remains valid under any later removal because the same quotient map acts on every label.

At a leaf query the current columns at w=T. If any fails, solve exactly for one failed column with §3, remove its cyclic subgroup by §4, and retry the leaf. Otherwise accumulate column orders by lcm. If the lcm stays ≤2^T, record it. If it crosses the threshold, the first crossing prefix has lcm q≤2^(2T). Compute modular Smith on its common numerators modulo q and remove a largest cyclic generator. Its order is q because the exponent of a generated group equals the lcm of generator orders. Retry. Every retry consumes a removal.

Now join adjacent nodes in a balanced binary tree, promoting an unpaired node unchanged. At a parent with child certificates a,b, the current subgroup is killed by q=lcm(a,b)≤2^(2T). Recompute exactly its current columns in batches at w=2T and put them over q. Compute modular Smith with transforms on these columns. Remove all cyclic factors in this decomposition larger than 2^T as in §4. The resulting image of this node is the quotient by precisely their direct sum, so its exponent is the largest surviving order, or one if none. Record it. This argument needs neither disjointness of the children nor a direct summand in the ambient group. At the root we have a number M≤2^T annihilating G(B), since the extra inverse columns are integral.

There are O(k) leaf attempts and O(k) batches per internal level. At any level the sum of widths l is n and each height is O(n). The tall Smith cost at that level is soft O(n sum(l^(τ-1)) T) ≤ soft O(n^τ T). At leaves, including retries, the cost is soft O(k n k^(τ-1) T), within soft O(k n^τ h) since k^(τ+1) n h = O(n^((τ+3)/2) h) and (τ+3)/2 ≤ τ+1/2 for τ≥2. The same estimates cover forming common numerators, transforms and chosen columns, while all presentation changes were charged in §4. Thus the whole tree costs soft O(k n^τ h). Using only the separate leaf certificates without the joins would not give the requisite small global modulus.

## 6. Recovering the complete list despite nonsplit removals

Write the final presentation and two selected inverse blocks as

    B = [ A  V ]     B^(-1) [ I ] = [ E ]
        [ *  * ]            [ 0 ]   [ F ].

Here V has r columns, F has r rows and M E,M F are integral. The original matrix A remains literally in the top left. Put G=G(A). From A E+V F=I we obtain the identity

    [M A^(-1)] = [C W],      C=A^(-1)V,      W=M F.

The right side describes the homomorphism onto M G. It is essential to use W. An arbitrary removal order need not be a Smith factor. For example quotienting Z/4 by its order-two subgroup leaves Z/2.

Compute C and F by r exact right solves on A and r exact left solves on the final linearization, projecting the old positions. All entries have O(N) bits by the minor bounds on the short matrices. Use D=the lcm of reduced denominators of C (one for an empty block), which divides |det A|. Balanced lcms of divisors cost at most soft O(N) per input in this use. Work modulo D on R=D C and W. If r=0 or D=1 the image is trivial. Otherwise compress W to r columns W V0 by the wide procedure of §2. Compute the tall product R(W V0) and its modular Smith decomposition. This yields the cyclic orders t_i of M G and, if desired, right combinations v_i of the original labels producing independent generators [M A^(-1)v_i]. Indeed the compressed columns generate the same image, and one composes V0 with the final right transform. The total additional cost is soft O(n r^(τ-1) N), within the budget since 2+(τ-1)/2 ≤ τ+1/2. All long vectors are used only in thin blocks. In particular R W itself is never expanded.

Independently compute the cokernel of A modulo M by square Smith in soft O(n^τ T). Its factors a_i are those of G/M G. In a cyclic decomposition of G with true Smith orders s_i, passing to this quotient replaces s_i by gcd(s_i,M), and multiplication by M replaces s_i by s_i/gcd(s_i,M). Both replacements preserve divisibility order, as seen at each prime. Thus after left-padding both lists by ones to n in ascending order,

    s_i = a_i t_i.

This finishes the list proof with a supplied prime. The absolute determinant is the product, and reduction modulo the odd good prime distinguishes the two signs.

## 7. Finding the prime within the same bound

We give the reduction to the preceding supplied-prime algorithm to avoid a probabilistic initialization. Use the first kh+1 odd primes, excluding any fixed exceptional primes for field algorithms. Compute ranks and a maximal minor for the best rank n-f over these fields. If f=0, stop. Each tested prime divides at least f Smith factors, so f(kh+1)≤N and f≤k. If I,J index the best minor at p, let E_S be the identity columns indexed by S and form

    B0 = [ A         E_(I complement) ]
         [ E_(J complement)^T    0   ].

Its determinant is the minor up to sign, so p is good for B0. Apply §§3-6 with that p to get |det B0|. Compute the bottom f-by-f block W0 of B0^(-1) by f exact solves. Schur complementation gives det W0=det A/det B0. Among the first 2(n+f)h+1 allowed primes choose an odd prime avoiding det B0 where W0 is nonsingular. One exists by Hadamard applied to the product det A det B0, and every such prime avoids det A. The supplied-prime call never invokes this search.

Sieving the first u allowed primes costs soft O(u) by the ordinary sieve and the prime number theorem. They have O(log(2nh))=O(h) bits. A product and remainder tree reduces a w-bit integer over this list in soft O(w+u), by passing residues from the product down to its factors. Thus the first ranks cost soft O(n²(h+kh)+kh n^τ) and the second list soft O((1+f²)N+f³ N) including classical elimination. The solves and supplied-prime call cost soft O(k n^τ h). All bounds fit. This establishes the unconditional deterministic list and determinant result.

## 8. Compact quotient maps

We give details because a lift of a cyclic generator from M G can have unwanted prime components, and a quotient by arbitrary cyclic subgroups does not give coordinate maps for free.

### 8.1 Splitting off the high orders

Keep the nontrivial t_i in ascending order, at most r of them. Write e=s_n for the exponent of G. For each v_i from §6 compute x_i=[A^(-1)v_i] by an exact solve. Project x_i to the primes dividing t_i by multiplying by the idempotent equal to 1 modulo gcd(e,t_i^ceil(log e)) and 0 modulo the complementary factor of e. This is obtained by modular powering and CRT. Continue to write x_i for the projected element. Its M multiple is unchanged. Its exact order h_i is t_i times the full part of M supported on t_i, since at every prime dividing t_i multiplication by M subtracts exactly the valuation of M from a strictly higher exponent. Thus h_i divide one another in this ordering. Put x_i=[P_i/h_i] with P_i reduced. In this section H1=diag(h_i) and P1 collects those columns.

The x_i generate a direct sum J. For each prime l the order-l elements (h_i/l)x_i for l dividing h_i are nonzero unit multiples in their order-l cyclic groups of (t_i/l) M x_i, which are independent since the M x_i form a cyclic basis. Any nonzero kernel of the direct-sum map would have an element of prime order, proving injectivity. In particular sum log h_i ≤ N. Also M J=M G.

There are integer rows U_i such that U_i x_j equals δ_ij/h_j modulo one. Compute them by §2 with common modulus e, input columns (e/h_j)P_j and target diagonal e/h_j. The kernel condition holds by independence. Additionally multiply row i by the idempotent on the primes of h_i in e. This preserves the pairings. On G[M], the subgroup killed by M, the value U_i x has order dividing h_i, because it is supported on h_i and each corresponding prime power of M divides h_i. Since G=J+G[M] by M J=M G, the same is true on all G. Consequently

    x ↦ (h_i U_i x mod h_i)_i

is a well-defined retraction in coordinates (take rational representatives of U_i x modulo one and clear h_i). Its kernel K gives G=J direct sum K, and M K=0 because M K lies in both K and J. Compute the high coordinate rows on original labels as h_i U_i A^(-1) modulo h_i by at most r exact left solves. U_i may be long, but there are only r of them. For M=1 the kernel is zero. When there are no high generators just take K=G.

### 8.2 Computing the low basis and its coordinates

Over Z/M the kernel of the stacked matrix with rows A and U represents K by z ↦ [z/M]. Indeed these are precisely the M-torsion classes in G killed by every U_i. Use the tall row compression of §2 on this (n+dim H1)-by-n matrix. Every discarded row is zero after a row equivalence, so the kernel is unchanged. Square modular Smith of the compressed matrix produces a cyclic basis for the kernel. For a diagonal entry d dividing M use the coordinate M/d of order d, and transform back by the right transform, ignoring trivial factors. Denote the basis by z_j of order b_j, written as fractions. All subsequent operations for this low group are skipped when it is trivial.

We must find the low coordinates on the original labels without expanding the full inverse. Reduce U_i modulo h_i to obtain rows U'_i. Let T1 be upper unit triangular with entries above the diagonal given by (U' P1)_ij mod h_j. Then (T1-U' P1) H1^(-1) is integral, because h_j divides h_i for i≥j. Form

    Z = [ I   0 ] [ I  P1 ] [ I   0       ]
        [-U'  I ] [ 0  T1 ] [ 0   H1^(-1) ]
    B1 = diag(A,I) Z.

This is integral with top blocks A and A P1 H1^(-1), bottom blocks -U' and (T1-U' P1) H1^(-1). The inverse of Z is integral. Exactly as in §4, [x] ↦ [Z^(-1)(x,0)] induces an epimorphism π:G → G(B1). Its kernel is J. Indeed modulo the integers the final columns of Z are (x_i,0), killed by the integral inverse of Z. Their subgroup has order det H1, the exact ratio of the two group orders. Thus π on K is an isomorphism and M kills G(B1). Importantly U' need not give the retraction on G.

The new top columns have magnitude ≤nH, and each bottom row has bit bound O(log h_i+log(2n)). Thus §3 applies with the original prime (the new determinant divides the old). Compute all π([A^(-1)e_j]) as inverse columns of B1 at precision w=T in batches. Compute the images of the z_j directly by applying Z^(-1) modulo M to their M-numerators padded by zeros. The triangular inversion of T1 modulo M uses ordinary block recursion, since its diagonal is one. On these independent image columns use the character extension of §2 with target diagonal M/b_j. Multiplying its rows by the M-numerators of the inverse columns and dividing the residues in row j by M/b_j gives the low coordinates modulo b_j. They vanish on J and are inverse to the chosen low basis. If the high list is empty B1=A and π is the identity.

The tall character solve at modulus e costs soft O(n r^(τ-1) N), the exact solves soft O(k n^τ h), and all dense computations at modulus M cost soft O(n^τ T). For A P1 use the sum bound on log h_i to split P1 into O(n) short digit columns and use one padded square product. For U' P1 the total scalar work is soft O(n r N) since each dot product uses lengths O(log h_i+log h_j). Reduction of the original long rows U modulo M or h_i is within the thin input cost.

### 8.3 Ordering and normalizing

We now have independent cyclic generators of G and their inverse coordinate rows on the labels, in two lists. To put the concatenation in divisibility order, use a sorting network of depth O(log² n), for example bitonic sort with unit padding. On orders a,b the comparator replaces them by gcd(a,b), lcm(a,b). For each prime power of lcm(a,b) swap the two components exactly when the exponent of a is larger. This is implemented by the CRT idempotent supported on a/gcd(a,b) in lcm(a,b). Apply the same swap to the two fractional generators and to their two **integer coefficient** rows, reducing coefficients modulo the new orders. The idempotent is one on the swapped primary parts and zero elsewhere, so this preserves inverse coordinates. Descending comparators reverse the two outputs. Each prime sees an ordinary numerical sort, proving the final order. The total log order is unchanged, and each level costs soft O(n(N+n)) by charging operands to the two input lengths. There are at most n nontrivial outputs since G is n-generated. Remove extra units or insert them with zero maps.

Write the resulting generators as [P_i/s_i]. Then A P S^(-1)=Y is integral and gives their classes in the cokernel. Compute Y by one digit-expanded product and exact divisions as above. The sorted rows give L. The two maps are inverse by construction. Finally the character extension argument in §2 applied existentially at modulus e gives W with W P_i ≡ e_i mod s_i, where e_i is the i-th identity column. This and A P_i ≡0 mod s_i give the reduced Smith massager property. It is unnecessary to output W. This proves the theorem.

## 9. Hermite corollary and scope of dependencies

For any nonsingular square input of order m and sum of column bitlengths D, §3's pure column expansion at digit length ceil(D/m)+ceil(log(2m)) gives a short square of order O(m). Projecting its fractional generators onto old variables is a group isomorphism: the auxiliary equations force every new coordinate modulo one from the old variables, and substitution recovers exactly the old equations. The same reasoning works for pure row expansion. Remove the added unit factors. By §8.3 this supplies a reduced massager in soft O(m^(τ+1/2)(D/m+log(2m))) bit operations.

For clarity, the following corollary uses the deterministic portions of [Labahn and Storjohann, §§4-8, especially Lemmas 45-47](https://arxiv.org/html/2605.07784v1#S8) as a separate external reduction. Given a reduced square massager, their HermiteBasis algorithm on the full index computes the row Hermite basis. The relation lattice of the massager is the row lattice of A since a row v annihilates all fractional generators exactly when v A^(-1) is integral. The only randomized calls in this reduction are the square massager calls on the two Hermite matrices T,K at each internal node. One does not call their rectangular random rank selection of §9.

More explicitly, after power-of-two padding the widths m halve, there are O(n/m) nodes of width m, and the log determinants D_v of the node moduli sum to log |det A| at each level. The two Hermite matrices at an internal node have orders ≤m and log determinants ≤D_v, so their column length sums are O(m+D_v) by the Hermite inequalities. The deterministic work outside the calls costs soft O(n^τ h) over the tree by Lemma 45. Replacing the calls by the preceding deterministic average-length algorithm costs per level at most

    soft O( m^(τ-1/2) (N+n log(2n)) ).

This is within the theorem's bound. Lemma 47 handles padding. Transpose for column Hermite form. The corollary relies on their deterministic Hermite reduction, not on the correctness or success probability of any randomized subroutine.

## 10. Verification scope

Run python3 -IB verify.py with assertions enabled (the script exits immediately if run under -O or -OO). The checker uses elementary exact arithmetic instead of the fast primitives. It compares with determinantal divisors, checks quotient identities, bounded reconstruction, skew digit expansion, and the two-way coordinate maps. The asymptotic bounds follow from the operation counts and named arithmetic results, not from timing the checker. The argument does not attain the deterministic matrix multiplication target, establish a lower bound, or provide a practical fast implementation.

The executed census covered all 2,112 nonsingular 2-by-2 matrices in [-3,3] and all 11,808 nonsingular ternary 3-by-3 matrices, each with two settings of the batch width and threshold. The deliberately tiny thresholds exercise branches that would be rare at the asymptotic choice. Including larger fixtures, 27,904 Smith lists agreed with independent minors. A separate 1,728 tests of lifted generators used all pairs of diagonal entries and all moduli from 1 through 12, perturbing the lifts by elements killed by M. Of these tests, 551 generator instances had unwanted prime components. In total 29,632 two-way map checks passed. The modular image tests covered all 2-by-2 matrices over moduli 4, 6, 8 and 9 (12,209 matrices). The run also checked 2,117 border identities, 2,368 lift decisions and three mixed digit expansions.

The tree checker uses exact rational inverses for its queries and integer Euclidean transforms for modular image calculations, with lifting checked separately by materializing small examples. It directly checks the massager congruence A P = 0 mod S (via integrality of Y = A P S^(-1)) and the two-way inverse coordinate identities between Y and L; it does not explicitly construct the dual matrix W or test W P = I mod S directly, which follows mathematically from independence via character extension in §8.3. It does not implement the HermiteBasis reduction, fast modular Smith, the fast Euclidean primitives or an asymptotically efficient sorting network.
