# F258 — Strictly more than factor two on large powers of a fixed 0/1 MM-probe tensor

**Result.** Take the fixed d=30, m=1 binary-coefficient probe tensor of F254: d probes of a 30×1 by 1×30 product. For sufficiently large tensor powers h, the identical coefficient tensor has

    R_R(T^⊗h) = R_C(T^⊗h) = 30^h,
    R_F2(T^⊗h) > (83/40)·30^h = 2.075·30^h.

Its asymptotic rank is nevertheless 30 over both fields (F257), and geometric border rank over each algebraic closure is exactly (30^h). This is an asymptotic **constant-factor** separation of exact ranks under all sufficiently large powers, not a separation of h-th-root exponents and not a full MM rank claim. The proof uses a code as a restriction to lower-bound bilinear rank, not to change the coefficient tensor or make an upper bound. No claim concerns any cryptographic scheme. No publication.

## 1. From an alleged bilinear tape to a distance-preserving binary code

Modulo 2 the probe tensor is the multiplication of (E=F_(2^{30})), up to invertible basis changes. The m=1 case is essential: both input spaces and output have that same E. Thus its h-th tensor power is multiplication in (E^{⊗h}≅E^s), where (s=30^{h-1}), by the same trace-dual conversion and genuine coefficient regrouping as F257. For (x∈E^s), left multiplication by x has binary matrix rank (30\operatorname{wt}_E(x)), because each nonzero component acts invertibly on its separate 30-dimensional base block and a zero component acts as zero.

Suppose a length-r binary tape has left factor bank (\ell_1,…,\ell_r). The binary linear map (C(x)=(\ell_j(x))_j) satisfies (\operatorname{wt}_2(C(x))≥30\operatorname{wt}_E(x)), since fixing x leaves at most that many active terms, each a rank-one map of the second input. Therefore C is injective, and on any E-linear subcode of (E^s) of relative distance δ it gives a binary linear code of dimension 30 times the E-dimension and distance at least (30δ s). This does not assume additivity of tensor rank across the s direct components.

## 2. Outer linear code and inner binary upper bound with strict numerical slack

Set δ=467/500. The elementary linear Gilbert–Varshamov count supplies, for all large s, a subcode of dimension at least (lfloor ho sfloor) and distance at least (lceilδ sceil) when (ho<1-H_Q(δ)), (Q=2^{30}). To see this in the exact regime, choose a uniform (E)-linear parity check with (s-lfloor ho sfloor) rows. Each nonzero word of forbidden weight is killed with probability (Q^{-(s-lfloorho sfloor)}); the number of such words is at most (Q^{s H_Q(δ)+o(s)}) by the binomial volume bound. Negative exponent makes the expected number less than one, and hence one check has no forbidden word.

Take (ho=539/10000). Since (log_2(Q-1)<30),
    (H_Q(δ)<δ+H_2(33/500)/30).
For (0<x<1), (H_2(x)≤x\log_2(1/x)+x/\ln2). At x=33/500 the log is <4 and (1/\ln2<3/2), so (H_2(x)<(33/500)(11/2)=363/1000). Thus (1-H_Q(δ)>33/500-363/30000=539/10000), as needed.

Assume for infinitely many h that (r≤lfloor(83/40)·30sfloor). Pad C applied to the outer code with zero coordinates to that length. The resulting binary code family has limiting-rate lower (ho/(83/40)) and relative distance at least (δ/(83/40)=934/2075). The [first McEliece–Rodemich–Rumsey–Welch bound](https://authors.library.caltech.edu/records/3mas1-6h321) (exact formula also in [Linial–Loyfer, Theorem 1](https://arxiv.org/abs/2303.16619)) gives rate upper (H_2(1/2-sqrt{δ'(1-δ')})) at (δ'=934/2075). The entropy argument is valid above and below via continuous bounds, with the integer rounding contributing only o(1).

All comparisons have simple exact rational certificates:
* (δ'(1-δ')>(199/400)^2), hence the entropy argument is (<1/400).
* (400^{10}<2^{87}), so using the same elementary entropy estimate gives (H_2(1/400)<(87/10+3/2)/400=51/2000).
* ((539/10000)/(83/40)>51/2000).

This contradiction proves the eventual lower. The real exact equality follows from the unchanged integer probe basis and simultaneous real diagonalization in F254. The known upper with a constant multiple from F257 still controls the h-th-root rate.

## Boundary of result

The outer-code restriction uses (m=1) in the seed. For a fixed seed with m>1, its power has (m^h) lanes per E-component, and the rank of a nonzero component slice remains 30, so this argument does **not** give the same coefficient normalized by ((30m)^h). It also does not give the rank lower for each small h. The coefficient tensor is the original 0/1 matrix-product probe tensor; no extension-field contraction is substituted for the finite base field. No priority claim before broader literature comparison.
