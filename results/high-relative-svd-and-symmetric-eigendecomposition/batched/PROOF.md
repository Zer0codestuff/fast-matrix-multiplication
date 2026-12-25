# Batched rectangular refinement of general integer high-relative eigensystem/SVD

Integrated refinement of [high-relative-accuracy SVD for arbitrary compact fixed-grid integer matrices](../integer/PROOF.md). The substantive numerical proof, full-rank deterministic/all-rank Las Vegas guarantees, strong multiplicative backward output and finite fixtures remain unchanged. This refinement improves its numerical bit exponent by sharing the exact high-order solve across the entire small spectral bank rather than treating the O(h) columns sequentially. The proof and finite checks are independently audited and reproduced.

## 1. Deterministic batched exact solve at the long rectangular exponent

Let M be a nonsingular d×d integer matrix with O(b)-bit entries, b>=log(d+1). Let Y be d×h with O(db)-bit integer entries, 1<=h<=d. Given a valid rational rectangular exponent R(beta) for multiplying N×N by N×N^(1+beta), h<=N^beta, d<=N, the exact rational solution bank M^-1 Y is computable deterministically in O~(N^R(beta) b) bits, padding by identity if d<N. Each column has a common O(Nb)-bit denominator and O(Nb)-bit numerators.

This is a direct simultaneous-bank extension of the published 2019 Birmpilis--Labahn--Storjohann (BLS) exact nonsingular deterministic algorithm, DOI 10.1145/3326229.3326263; https://cs.uwaterloo.ca/~astorjoh/issac19.pdf. We credit their full machinery, not a new inverse construction. Direct primary §3 Lemma 2, Fig. 1/Corollary 7; §10 Theorem 21; §11 Theorem 22, Fig. 8 and proof.

Precompute the reduced 2-massager (permutation P, unit triangular M0, diagonal S with powers of 2) and short-integer U=M P M0 S^-1 of odd determinant. By Theorems 18/21 and the determinant bound, this costs O~(N^a b), with a the square exponent, ||U||<=N||M||, and sum of column bitlengths of M0 bounded by O(N b): off-diagonal entries in a column are below its diagonal massager power and product of those powers divides |det M|. Thus O(N) total nonzero short base-2^O(b) column-digit occurrences suffice for M0. Let e=log2 S_NN.

The DoublePlusOneLift sparse inverse formula for U^-1 mod 2^q (q=O(Nb) chosen from the common Cramer bounds of M,Y) consists of O(log N) short N-square matrices with bitlength O(b), shifts by known powers of 2, additions and reductions. Its preparation costs O~(N^a b), independent of h. The update of the two accumulators in BLS Fig.1 is literal for any number of RHS columns, with the initial bank Y in place of its identity/one-vector input. A short matrix times any long N×h bank mod 2^q is computed by splitting all h columns into O(N) short radix digits, concatenating at most O(Nh) digit columns, performing ONE rectangular short product and reassembling each output column low-to-high with carries, keeping q bits. This is precisely BLS Lemma 2's digit identity; the paper used width×precision O(N) so that product could use one square call, whereas here we invoke the rectangular shape. Exact integer products are recovered from fixed rational bilinear bases with only log N coefficient-word overhead. All stored digit lists, shifts, modular residues and carry banks fit O~(N² h b) bits per update, paid by the output-size lower bound R(beta)>=2+beta.

In Fig.8, after computing y=U^-1Y mod 2^q, form z=2^e S^-1 y by exact coordinate shifts. Then 2^e M^-1Y=P M0 z mod 2^q. To handle the long-but-column-compressible M0, write M0=sum_l M_l X^l, z=sum_j Z_j X^j in X=2^O(b). Remove the zero column-digits of M0 and concatenate the remaining O(N) short columns into A*. For every output digit index j and RHS column c, form one short column B* indexed by the retained pairs (l,i), with entry (Z_{j-l})_{i,c}, using zero outside the digit range. The product A* B* gives all uncarried coefficients of M0 z mod X^p0, p0=O(N). Its dimensions are N×O(N) by O(N)×O(Nh), exactly the same shape. Signed carry/CRT-free modular reconstruction and permutation cost soft O(N² h b). This is BLS Theorem 20's explicit packed convolution and Theorem 22 final-step proof, extended to a full rectangular bank; no long square inverse is expanded. Using a slightly larger dyadic q than needed to fit the radix and then reducing preserves residues.

Apply their rational reconstruction separately to each of the Nh entries with a common bound on numerator/denominator from Cramer's rule, then divide by 2^e. The denominator of each reduced column entry divides det M (before or after common RHS grid scaling), so the per-column LCM has O(Nb) bits. A balanced gcd/LCM tree and numerator assembly cost soft O(N² h b). The precomputations and all O(log N) rectangular operations therefore give the theorem. The exact integer rank certificate in the main all-rank version remains the only non-spectral algebra randomization.

## 2. Numerical exponents with the complete original scope

In the main proof replace ceil(sqrt N) by ceil(N^beta) and L by 4 ceil(N^(1-beta)) b. Exact nonzero singular-value product budget implies O(N^beta) actual small directions, irrespective of total nullity. Everything else in §§1–4 uses the same accuracy guards and works uniformly in beta. The initial deterministic soft-linear bit-precision kernel costs
    soft-O(N^(a+1-beta) b + N^a p).
Use the batched exact solve above for the O(h) right-hand sides of each fixed short coefficient system; short-times-long multiplication of solution banks by the original C_R/D is the same rectangular digit packing. Their cost is soft-O(N^R(beta) b); rank and preparation are smaller. Finally, all high-precision skinny Gram/compression and small-root calculations cost
    soft-O(N^(2+beta(a-1)) b + N^(1+beta(a-1)) p).
Grid widths and the p>Nb direct case are unchanged. Consequently the full theorem has exponent
    max(a+1-beta, R(beta), 2+beta(a-1))
on the b term, plus soft-O(N^a p), for any fixed beta in (0,1). This is actual finite-bit complexity; no partial communication/output approximation or approximate inverse solves.

**Published-only numerical bound.** Alman et al. SODA 2025, Table 1, directly checked https://arxiv.org/html/2404.16349v2, gives a=2.371339 and R(.5)=2.794633, R(1)=3.250035 with arbitrary exponent slack. By standard tensor-product shape interpolation at rational beta=27/50, 
    a+1-beta = 2.831339,
    R(beta) <= .92*2.794633+.08*3.250035 = 2.83106516,
    2+beta(a-1)=2.74052306.
Hence the entire relative SVD and signed symmetric eigenframe theorem has bit exponent <=2.831339 plus arbitrary slack on the published rational basis. This is narrower than the common square-only n^{a+.5} ledger, and is retained only integrated with the underlying substantial general theorem.

**Conditional late-2026 arithmetic bound.** The explicit named rectangular formal-rank upper in Uznański 2610.10494v2 and Amanov--van den Berg--Zuiddam 2610.30054, R(beta)<=2+beta+1/[4(1+beta)] for beta>=0 by cyclic permutation, is admitted as a rational arithmetic hypothesis. With a=9/4 and beta=68/125=.544,
    a+1-beta = 2.706,
    R(beta)<=318/125+125/772 <2.706,
    2+beta(a-1)=2.68.
Thus <=2.706 plus slack conditional on that exact rational rectangular curve. No new ordinary MM exponent or new claim about those preprints is made. The unconditional main theorem and the published-only refinement do not depend on them.

Primary overlap gate: direct BLS Fig.1/Lemma2 and Fig.8 explicitly handle m RHS in SpecialSolve under the dimension×precision invariant, and the final exact solver states a one-vector theorem; we credit all of their exact bank algebra and merely exploit a different rectangular multiplication shape. Searches arXiv/GitHub/2025–26 on batched exact integer solve and all-integer relative SVD found no already faster equal-scope relative SVD theorem. Other integer solve or fractional inverse bounds do not automatically provide the relative spectral split, opposite-space transport, or signed multiplicative backward guarantees of the main proof.

Exact fixture checks are signed digit pack/assembly on short and column-compressible left banks, and exact rational exponent crossover control; the underlying numerical fixture is the full separately frozen main replay. The finite replay checks exact identities, not an observed complexity exponent.
