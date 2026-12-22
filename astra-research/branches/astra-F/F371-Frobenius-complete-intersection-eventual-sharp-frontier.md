# F371 — A growing nonmonomial complete-intersection family with exact eventual pole frontier

Let \(q\ge3\) be a prime power, \(K\) any field containing \(\mathbf F_q\), and
\[
 A_q=K[u,v]/(u^q,\ v^q-u^{q-1}v).
\]
Its standard \(q^2\)-dimensional basis is \(u^i v^j,\ 0\le i,j<q\), with nonzero socle \(u^{q-1}v^{q-1}\). For full multiplication, or just \((I,M_u,M_v)\), define the minimum per-product Laurent pole b(k) at cap \(q^2\) and normalized bias \(O(t^k)\). Put
\[
 s=\lceil k/q\rceil,\quad e=\lceil k/(q-1)\rceil,\quad
 \delta=(q-1)e-k,\quad \ell=\lceil(k+s)/q\rceil.
\]
Then whenever
\[
    e>s,\qquad k\ge (q-1)s+\delta,\qquad (q-1)\ell\ge (q-2)e+s,
\]
the exact pole is \(b(k)=(q-1)(e+s)\). In particular this holds for every sufficiently large k at fixed q (e.g. \(e-s\ge(q-1)(q-2)\) suffices), and on the subsequence of k divisible by \(q-1\) with \(e>s\) already by the Jacobian lower alone. Without the guards, for \(e>s\) the displayed expression remains an upper; no general sharpity claim on uncovered orders. This is a fixed-format, formal order theorem and not an unrestricted matrix multiplication rank or exponent improvement. It extends the q=2 mechanism from F369 to growing nonmonomial dimension with a new slope-cluster test.

### 1. Arbitrary minimum-count tape and its two cyclic relations

Normalize the identity slice as usual. The two generators commute and share actual complementary projectors of pole ≤b, with distinct joint profiles \((u_i,v_i)\) and original unit cyclic because the nearby product-basis vectors remain a basis. Consequently the exact profile relations are
\[
 P_i=u_i^q-R(u_i,v_i)=0,\qquad S_i=v_i^q-u_i^{q-1}v_i-H(u_i,v_i)=0,
\]
where the coefficients of R,H in the \(q\times q\) monomial basis are \(O(t^k)\). Both profiles have positive valuation by nilpotent specialization, and \(v_t(u_i)\ge s\) by the first relation. If \(v_t(v_i)<s\), the least term \(v_i^q\) in the second relation has val \(<k\), contradiction. On any pair, writing \(d\) for the least valuation of the two differences, both \(R_i-R_j,H_i-H_j\) have val≥\(k+d\). In particular all \(u_i-u_j\) have valuation ≥\(\ell=\lceil(k+s)/q\rceil\).

### 2. Lower if every u-profile loses its first digit

Suppose \(v_t(u_i)\ge s+1\) for every i. The two-row Jacobian for the relations has first row of order ≥k because \(d(u^q)=0\), and second row of order ≥\(\min(k,(q-1)s+q-2)\): the two target derivatives are \(-(q-1)u^{q-2}v\) and \(-u^{q-1}\). Its determinant has valuation at least \(k+\min(k,(q-1)s+q-2)\), which is at least \((q-1)(e+s)\) under the guard \(k\ge(q-1)s+\delta\), since \(0\le\delta\le q-2\).

That determinant bounds the **actual** projector pole by F369's elementary selector: its telescoping divided-difference determinant between X and the particular joint node ω vanishes at all other joint nodes and equals the Jacobian at ω. Its reduction mod t is \(u^{q-1}v^{q-1}\) (u-first telescoping has first row \((u^{q-1},0)\) and second lower-right term \(v^{q-1}\)). It therefore acts on e with a nonzero constant term and equals the Jacobian scalar times \(P_\omega e\). It follows that \(b\ge\) the Jacobian valuation. Even without the extra u valuation this argument gives \(b\ge k+\min(k,(q-1)s)\).

### 3. Lower if at least one first u digit is nonzero

The hypothesis \(e>s\) implies \(k>(q-1)s\). The pair difference relation above gives \(v_t(u_i-u_j)>\!s\) for all i,j, so in this branch all u have the same nonzero leading digit \(a\) at order s. At scale \(t^{qs}\), the second relation has a common right-side leading constant across all nodes (any pair difference has val≥\(k+s>qs\)). Their leading v digits therefore solve one residue polynomial \(b^q-a^{q-1}b=c\), with at most q distinct roots over K, irrespective of how large K is. Call those leading ratios \(b/a\) the slope classes.

If a pair in one slope class had least difference valuation \(d<e\), its u-difference has valuation >d because \(q\,v_t(\Delta u)\ge k+d> qd\). So the v-difference has valuation d, and d>s by the same-slope assumption. Now \(\Delta(v^q)\) has val \(qd>(q-1)s+d\), whereas
\(\Delta(u^{q-1}v)=u_i^{q-1}\Delta v+(u_i^{q-1}-u_j^{q-1})v_j\) has val **exactly** \((q-1)s+d\) (the second product has strictly larger valuation). This contradicts the right-side difference bound \(k+d\). Thus every same-slope pair agrees to order e in both coordinates.

Choose any one slope class with anchor \(u=c_0\) at an actual node. For each other class choose an actual node ratio \(\lambda=v_i/u_i\), regular because all u have valuation s. Fill the list to \(q-1\) ratios with any regular constants when needed. Test on the normalized operators the polynomial
\[
          (u-c_0)^{q-1}\prod_{\lambda}(v-\lambda u).
\]
Its limit in the target algebra is the socle \(u^{q-1}v^{q-1}\), since \(c_0\to0\) and every other term contains \(u^q\). In the selected slope class each profile value has order at least \((q-1)e+(q-1)s\). In any other class one of the q−1 factors \(v-\lambda u\) has order ≥e, and the rest each ≥s, while \(u-c_0\) has order ≥\(\ell\). Thus its valuation there is at least \((q-1)\ell+e+(q-2)s\), which is ≥\((q-1)(e+s)\) precisely under the final guard. Against the actual projector pole bound this proves the lower simultaneously on all profiles, not only in the selected class.

The sufficient threshold follows since
\[
(q-1)\ell-(q-2)e-s\ \ge\ [e-s-(q-1)\delta]/q,
\]
and \(k-(q-1)s-\delta=(q-1)(e-s)-2\delta\).

### 4. Explicit optimal upper in the regime

Take \(a=t^s,\ \epsilon=t^e\) and all nodes \(u\in a+\epsilon\mathbf F_q,\ v=u\,\eta\) for \(\eta\in\mathbf F_q\). They are distinct, and u has order s throughout since e>s. Their exact equations are
\[
  u^q=\epsilon^{q-1}u+a^q-\epsilon^{q-1}a,\qquad
  v^q=u^{q-1}v .
\]
The right side of the first differs from the target relation by \(O(t^k)\). Reduction in the \(q\times q\) monomial basis is integral (first decrease v-degree then u-degree), so full multiplication has this bias. Interpolation holds by first looking at the q values in each u-fiber and interpolating in \(\eta\in\mathbf F_q\) at constant spacing. For output exponent j, divide its decoded coefficient by \(u^j\), costing js poles, then interpolate those data across the \(q\) u nodes, costing \((q-1)e\). The maximum is \((q-1)(e+s)\). Clearing and truncating regular output entries through degree \(b+k-1\) gives genuine polynomial factors for the chosen bias. The literal generator only restriction uses the same atoms. This does not posit interpolation as a premise in either lower branch.

### Verification and remaining edge

Run python3 f371-replay/verify_Frobenius_complete_intersection_frontier.py: 26 prime interpolation fixtures, 88,836 exact monomial evaluations, 87,792 exact slope-difference valuations, 5,015 integer guard tests. Proof covers finite prime powers and extensions without restricting to those fixtures. The divided-difference and Jacobian mechanism has classical background [Scheja–Storch 1975](https://doi.org/10.1515/crll.1975.278-279.174); the motion and valuation argument uses the tools in F364–F369, not a priority claim on smoothability. The equality for all k and the all-power mixed-width generalization are not asserted; can fail to follow from this slope test when the integer guard loses a small valuation unit. No publication.
