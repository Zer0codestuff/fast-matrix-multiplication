# F262 — Disjoint-bank extraction and >3.5 field gap on unbounded 0/1 single seeds

Two distinct outputs:

1. Over F_q, if E=F_(q^e) with e>q, then for **every** three-tensor S,
       R_q(S⊕mul_E) ≥ R_q(S)+2e.
   For binary degree 3 this is equality (μ₂(F₈)=6, F251), yielding exact rank R_F2=2·3^h for every tensor power of the d=3 folded 0/1 probe (real/C rank 3^h). The finite-field improvement over 2e−1 matters because the quotient can be an arbitrary tensor.
2. There is an unconditional explicit family of 0/1 probe tensors on the real n×1 by 1×n product, n=(101^k−1)/2, with R_R=R_C=n but
       R_F2 > (354/101)·n > 3.5·n
   for all sufficiently large k. This bound is for individually growing seeds, not for sufficiently high powers of a fixed seed; F260/F261 are the uniform-in-power results. No rank or exponent claim for full matrix multiplication.

## 1. Two-bank extraction lemma

Take an arbitrary length-r tape for S⊕mul_E indexed by I. In the first two modes restrict each term's forms to the E-summands, producing two vector matroids on I. For U⊆I, set V=I∖U, and let X,Y be the left and right simultaneous annihilators in E of the forms with indices in U. Let a=max(dim_Fq X,dim_Fq Y). Restrict just the larger of X,Y in its own mode, and keep the other E argument unrestricted. In this restriction, none of U is active, and for each nonzero input in the restricted mode the fixed-input map in the other mode has rank e, since multiplication by that nonzero field element is invertible. Therefore the restricted bank on V gives a linear encoding of an a-space with Hamming distance ≥e. It is injective by that distance (or by the multiplicative unit).

If a=0, trivially |V|≥2a. If a=1, |V|≥e≥2 for the case e>q. If a≥2, pick a−2 independent forms of the bank on V and restrict to their simultaneous kernel (dimension exactly 2). The a−2 corresponding slots then vanish. Each remaining nonzero form on a 2D space is nonzero on exactly q of its q+1 lines. Averaging the ≥e active-slot bound over projective lines gives

    |V| ≥ a−2 + ceil[(1+1/q)e] ≥ a+e ≥ 2a ≥ dim X+dim Y.

The middle inequality uses e>q. Thus for all U,
    |V|+rank_left(U)+rank_right(U) ≥ 2e.
By Edmonds' matroid union rank formula, their union has rank 2e, so there exist two *disjoint* sets of slots constituting bases of the two E-restricted banks (each size e). For each input of S, fill the corresponding E-coordinate by the unique linear solution that makes its chosen bank zero. These are allowed graph restrictions and extinguish 2e **distinct** slots. Project output onto S: the E-product from those graphs lies exclusively in the E output and disappears, so what remains is a tape for S. Thus R_q(S)≤r−2e. The use of only two modes is crucial: replacing output projection by a third graph generally would leave an extra E contribution and does not prove a 3e extraction.

For any base field, the same method gives ≥R(S)+2e−1: if both X,Y are nonzero, restrict both, choose dim X−1 independent forms in the restricted first bank (which is injective), and fix any nonzero x surviving. At least dim Y slots are still active since y↦xy is injective on Y. If just one of X,Y is nonzero, one-sided restriction already gives |V|≥e. Matroid union yields disjoint independent sets of total size 2e−1; graph equations for each bank are surjective because its selected restricted forms are independent, so choose a linear section even for incomplete bases. In degrees 1,2 over F₂ this lower matches field ranks 1 and 3. Together with degree 3 it proves exact rank additivity with arbitrary S for each binary extension of degree ≤3, separately; no direct-sum rank conjecture is used at larger degree. Binary d=3 endpoint loop path has reduction x³+x²+1, irreducible (no F₂-root); modulo 2 its h-th power is a product of 3^(h−1) degree-3 fields, giving the announced exact 2·3^h over F₂. The original probes are literal 0/1.

## 2. One-field coding bound with rational MRRW slack

Let μ₂(e)=R_F2(mul_F_(2^e)). Any length-r tape embeds E linearly via the left bank into a binary linear code of dimension e, distance at least e: the fixed nonzero input acts by an invertible e×e matrix. If r≤(88/25)e along an unbounded sequence, padding to floor((88/25)e) supplies limiting rate ≥δ=25/88 and distance ≥δ. The first [McEliece–Rodemich–Rumsey–Welch bound](https://authors.library.caltech.edu/records/3mas1-6h321) (exact formula in [Linial–Loyfer, Theorem 1](https://arxiv.org/abs/2303.16619)) contradicts this. With u=491/10000, exact δ(1−δ)>(1/2−u)² gives the entropy argument <u. We have
    log₂(1/u)<87/20 by 10000^20<491^20·2^87,
    1/ln2<29/20 by ln2>2(1/3+1/81)=56/81>20/29.
Also −(1−u)ln(1−u)≤u−u²/2 by integrating −ln(1−u)≥u, or differentiating the difference. Thus H₂(u)<u·87/20+(u−u²/2)·29/20=1132128651/4000000000<25/88, strict slack 46584839/44000000000. It follows that μ₂(e)>(88/25)e for all sufficiently large e. The asymptotic single-field ~3.52 bound is classical; this is a self-contained rational instantiation of its coding transfer rather than a priority claim.

## 3. 101-folded path and conclusion

Use P_j(L_n) as the exact integer 0/1 probes of F254/F261 for n=(101^k−1)/2. Over R the usual split gives rank n. Modulo 2, the same root argument as F261 yields pairs ζ+ζ^−1 where ζ≠1, ζ^(101^k)=1. Here 101 is prime, ord_101(2)=100 (2^50=−1, 2^20=95), and 2^100≡9293≠1 mod101². Binomial lifting gives ord_(101^i)(2)=100·101^(i−1) by induction: if v_101(v−1)=j≥1, v_101(v^101−1)=j+1. Consequently the inverse-pair Frobenius orbits for ζ of order 101^i are each the whole primitive inverse-pair class, of degree e_i=50·101^(i−1), one per i. This is unconditional arithmetic at a **fixed** prime, not an Artin conjecture about many primes. As in F261 the cyclic realization and trace basis identify the original binary probes with multiplication in the product of those fields.

Keep largest field of degree e=50·101^(k−1); remove all others using the lemma since every degree is ≥50. Repeatedly applying the same lower gives
    R_F2 ≥ μ₂(e)+2(n−e) > 2n+(88/25−2)e > (354/101)n
for sufficiently large k, using e/n>100/101. For the F261 3^k family itself, keeping its largest field e=3^(k−1) and removing others at charge 2e_i for e_i≥3 and charge 1 for degree 1 gives R_F2≥μ₂(e)+2(n−e)−1. Since e/n>2/3, its **h=1** ratio is asymptotically at least 226/75≈3.0133. Neither use lets one count the largest-field improvement once per copy in a true tensor power.

## Replay and scope

python3 f262-replay/check_packing_and_ratio.py verifies 33,866 matroid subset ranks on exact field tapes and 120 disjoint basis assignments with both nonzero graph fills in a mixed tape; also verifies the MRRW slack, the 101 arithmetic and the first path's degree-50 binary irreducibility. The direct-sum lower follows from the proof, not the finite replay; [Edmonds' matroid partition paper](https://upload.wikimedia.org/wikipedia/commons/2/2d/Minimum_partition_of_a_matroid_into_independent_subsets_%28IA_jresv69Bn1-2p67%29.pdf) is the source of the matroid union theorem. The known Alder–Strassen bound for an algebra is not a license to add a full field rank to an arbitrary tensor, while the two-bank extraction lower is explicit about how much can be added. Finite-root splitting and MRRW are established methods; no exhaustive priority claim and no publication.
