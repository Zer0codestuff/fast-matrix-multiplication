# F259 — Exact-rank ratio strictly above 2.1 for powers of one explicit 0/1 matrix-product probe tensor

Let T be the d=330, m=1 tensor of F254. This is obtained simply by reading 330 specified 0/1 linear probes of an ordinary 330×1 by 1×330 product. For every sufficiently large h,

    R_F2(T^⊗h) > (21/10) · 330^h,
    R_R(T^⊗h) = R_C(T^⊗h) = 330^h.

Thus this explicit binary-coefficient example is stronger than the previous d=30 ratio 2.075 (F258). This is only an exact-rank separation under all sufficiently large powers, not a difference in h-th-root rank or in ordinary full-product exponents. The probe tensor itself is fixed, not selected as h grows.

## Exact instantiation of F258

Write Q=2^330, use outer relative distance δ=923/1000 and asymptotic outer rate ρ=757/10000 in the GV argument. For x=1−δ=77/1000, x>1/16 gives log₂(1/x)<4, and 1/ln2<3/2. Hence H₂(x)<(11/2)x and

    1−H_Q(δ) > x−(11/2)x/330 > ρ.

An alleged family of binary tapes of length at most (21/10)·330^h, padded to the floor of that number, would give binary linear codes having asymptotic rate at least ρ/(21/10)=757/21000 and relative distance at least δ'=923/2100, by the same restriction to a high-distance E-linear outer subspace as in F258. In particular every nonzero E-component contributes exactly 330 to the rank of the fixed-input map; this is why m=1 is used.

The first McEliece–Rodemich–Rumsey–Welch bound gives rate at most H₂(1/2−√(δ'(1−δ'))). The argument of H₂ is smaller than u=37/10000 because δ'(1−δ')>(1/2−u)². Also (10000/37)^10<2^81, so

    H₂(u)<u·(81/10+3/2)=111/3125<757/21000.

The eventual contradiction has exact rational slack at least 277/525000. Replay with python3 f259-replay/check_ratio.py. The proof of the linear GV and algebra-to-code transfer is in F258, with the original references for MRRW. Rank equality in characteristic zero and the fixed 0/1 probes are from F254; the equal asymptotic rank is from F257.

Do not infer a 2.1 gap for each small h, for a seed with more than one inner lane, or for full matrix multiplication. No priority claim or external dissemination.
