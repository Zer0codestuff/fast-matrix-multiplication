# F302 — Precision/depth tradeoffs for approximate probe tapes, and a sharper dyadic 0/1 family

**Main extension.** The F290/F291 depth occupancy obstruction below \((3-\epsilon)N\) also holds when the target is matched only to p-adic precision proportional to the tensor-power length. It becomes a quantitative tradeoff between actual slot denominators, precision, and rank, not just an exact-identity obstruction. In particular it does not rely on compactness of bounded-denominator tape coefficients. This is about p-adic coefficient approximation in the specified fixed integral basis; it is not itself a lower bound on geometric border rank.

## 1. Finite approximate weighted substitution

Use the F291 order \(\mathcal B\otimes\bigotimes_i R[u_i]/f_i\), \(R=\mathbb Z_p\), its integral monomial basis and submultiplicative weight \(\rho=\min_\gamma(v_p(x_\gamma)+\deg_w u^\gamma)\). Let \(T\) be multiplication and \(T'\) any bilinear map of rank at most \(r\) given by a tape of \(r\) actual slots with \(T'-T=E\) coefficientwise divisible by \(p^M\). Normalize primitive input factors as in F290. Let \(B\ge0\), count slots of intrinsic depth \(>B\) by \(b_B\), and assume \(M>B\).

Pick a band of weights between \(a>0\) and \(c\) with \(2a-c>B\). As in F290 project the bad output span's intersection with the band lattice, giving an integral inside-the-band projection \(\Pi\) to a coordinate complement \(H'\), losing at most \(b_B\) dimensions. Pick any set \(\mathcal S\) of original output monomials (including their auxiliary basis coordinates) of weights \(<M-2B\), **each admitting a split into two submonomials of weights strictly below \(a-B\)**. Then
\[
 r+2b_B\ \ge\ 2\dim H+|\mathcal S|.
\]
Neither \(E\)'s flattening ranks nor its support are restricted, and the bad slots may have arbitrarily large poles.

**First bank.** On \(H'\), \(\Pi T'(x,1)=x+\Pi E(x,1)\). The added matrix entries are divisible by \(p^M\), so this matrix has integral inverse because \(M>0\). Multiply by that inverse and by \(p^B\) to see that the good first forms restricted to \(H'\) span a lattice containing \(p^B(H')^*\); all bad outputs still vanish under \(\Pi\) exactly. Select a basis of this generated lattice from the actual restricted first forms, not merely a field basis. The common kernel \(U\) is again a graph with \(p^{-B}H'\) corrections. The good first forms evaluated on the lifted unit \(1+\Delta_1\) remain integral by the same subtraction of their *integral* basis coordinates.

**Second bank.** On \(H'\), the projected slice of \(T'\) at the lifted unit equals \(I+\Pi T(\Delta_1,\cdot)+\Pi E(1+\Delta_1,\cdot)\). The multiplication correction is divisible by \(p\) by the old bound \(2a-c>B\). The approximation correction has band-coordinate valuations at least \(M-B>0\), as the unit lift's worst coordinate valuation is at least \(-B\). Thus the slice inverse is integral and the other good second forms restricted to \(H'\) generate a lattice containing \(p^B(H')^*\). Choose its actual-slot basis; its graph kernel \(V\) again corrects inside \(p^{-B}H'\). The two good banks are disjoint.

**Unprojected output minor.** For an allowed output \(g_\mu u^\alpha\), lift \(g_\mu u^\beta\) and \(1_{\mathcal B}u^\gamma\) with an admissible split into \(U,V\). The two original weights are below \(a-B\); the lifts' graph corrections are at least \(a-B\) in weight. Thus the multiplication deviation from \(g_\mu u^\alpha\) has weight \(>\deg_w u^\alpha\). Each input's worst coordinate valuation is \(\ge-B\). The perturbation \(E\) on their product consequently has every coefficient of valuation \(\ge M-2B>\deg_w u^\alpha\), and hence has weight \(>\deg_w u^\alpha\). It preserves the same weighted unit determinant in F290, on these coordinates of the **original output**, not projected away by \(\Pi\). The surviving tape has at least \(|\mathcal S|\) slots, and adding the two deleted banks proves the finite inequality.

## 2. Positive precision/depth slopes beyond 2N

In the isotropic F290 case set \(D=h(d-1)\) and choose \(a=\lceil(1/2-\tau/2)D\rceil,\ c=\lfloor(1/2+\tau/2)D\rfloor\) as integer degrees (divide by \(d\) to obtain the weights above). One may take all output degrees at most
\[
 \min\big(D,\ 2(a-dB-1),\ d(M-2B)-1\big).
\]
Thus if \(D\ge4/\tau\), \(B\le(1/4-\tau)D/d\) and \(M-2B>(1/2+\tau/2)D/d\), the same Hoeffding argument yields
\[
 r+2b_B\ge(3-5e^{-\tau^2 h/2})N .
\]
Equivalently, if approximate precision scales as \(M\ge\eta D/d\) with fixed \(\eta>1/2\), the proof covers all fixed caps \(B\le\gamma D/d\) with \(\gamma<\min(1/4,(\eta-1/2)/2)\), up to both needed rounding margins. For fixed \(r\le(3-\epsilon)N\) and large \(h\) a linear fraction of actual slots breach every such cap, even for \(r>2N\). In the anisotropic case one uses the F291 weighted split up to \((1/2+\tau/2)D_w\) and exactly the additional strict condition \(M-2B>(1/2+\tau/2)D_w\). Arbitrarily good sequences with unbounded denominators, such as a geometric degeneration, are not excluded.

## 3. Old literal dyadic path, larger depth slope

In F287 take the *same* literal loop-free 0/1 path seed on \(d=2^k-1\) vertices. Its \(P_d\) has roots in the real 2-power cyclotomic levels, all of 2-adic valuation at least \(w=1/e\), \(e=2^{k-1}\), with the zero root interpreted as valuation \(+\infty\). Therefore its coefficient of index \(j\) has valuation at least \((d-j)w\): it is the corresponding elementary symmetric sum, and every summand has that valuation floor. This is exactly F291's hypothesis, even though \(P_d\) is reducible and not itself Eisenstein. Its original probe identification uses unimodular basis changes. The weighted range is
\[
 D_w/h=(d-1)/e=2-2^{2-k},\qquad H_{\mathrm{eff}}=h .
\]
For every fixed \(k\ge2,\epsilon>0,\delta>0\) with positive threshold, any \(r\le(3-\epsilon)d^h\) exact tape has at least \((\epsilon/2-o_h(1))d^h\) actual terms of dyadic depth above \((1/2-2^{-k}-\delta)h\). The same asymptotic lower applies if the target is matched to coefficient precision \(M\ge D_w\) (or any fixed positive slack above the needed \(2B+(1/2+\tau/2)D_w\)). For \(k=2\) this gives a slope \(1/4\) on the literal 3-vertex path probe above \(2N\), distinct from the p7 folded cubic \(1/6\) in F290; at exact optimal rank the original F287 stronger slope still applies. These are lower bounds for the same fixed monomial/physical probe lattice, not a basis nonintegrality artifact or a claim that the resulting slope is sharp.

## Replay and scope

The underlying rank/determinant mechanism is F290/F291. The approximation step is new only in the first two slice inverses and the unquotiented determinant error, with the three precision charges tracked explicitly. The exact replay checks dyadic coefficient weights directly from the path recurrence and tests positive-depth weighted graph products under integral perturbations; small cases illustrate the valuations but do not replace the proof. No public novelty claim beyond the cited private structure and no full MM claim.
