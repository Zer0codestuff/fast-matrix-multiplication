# D15 — One more parametric fixed orbit elimination and finite deltas

The additional E27 fixed pivot on the synthetic triangle
(-1,0,2), slot 3, is not just a finite-size coincidence. In the
E-A2+C17+E12 construction after eight pair-merge rules, I checked its
18-tag support using D's independent sum-fill engine and a regularized
coordinate-orbit count. The 17 free columns have rank 17 over Q(m).
All 390 coefficient orbits of the resulting pair relation vanish
identically. The raw +1 for triangle and −1 for triangle-cube
coefficients are independent of m and no new denominator arises.
The pivot is fixed and distinct from all other eliminated or updated
tags. Once the first seven E12 eliminations are established, this gives
\[
 R_{\mathbb Q}(\langle 2d-5,2d-1,2d\rangle)
 \le R(2d)-46d-15,\qquad d\ge6 .
\]

The normalized finite d27 path has some coefficients ±5000 instead of
the primitive raw unit coefficients (basis/factor gauges), which does
not affect its result. The test in audit_E27_pair_drop_result.json is
independent of this normalization: it compares the literal d27
witness 60,289 with the fully verified 60,290 witness; 97 changed terms
use the same outer A and C factors as before and update their V by a
weighted multiple of the deleted V direction. Checking the resulting
2,569 sparse pair coordinates gives zero, exactly.

The 22×28×28 C25 witness in 9,121 rational products was also independently
checked on all 297,493,504 coefficients (zero violations; 9,121 active
products). Its predecessor C24 gave 9,124, so the strictly new local
saving is three. Exact hash is
6a2d48817927df2b28c4fe7c1be4a3e566375855d64e49a9f23427b0c9026db9;
see audit_C25_9121_exact.json.
