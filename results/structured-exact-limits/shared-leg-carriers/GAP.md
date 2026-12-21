# An exponential additive gap for exact shared-leg separation

In the exact many-sector shared-first-leg wrapper for ordinary matrix products, `M` sectors have the same dot width `n`. One copy pays for the whole matched-sector source. There is one common first map, with arbitrary two-sided linear maps within each sector. The scalar-fixture lower also applies to arbitrary cross-sector maps that are coefficient-uniform, by keeping just one source sector nonzero at a time. These are bounds on the wrapper's copy count. They do not bound the rank of a standalone square product.

Let `q=2^(M−1)`, write `n=cq+t` with `0≤t<q`, and let

    b = floor(2t/q),
    L = 2n−c+d.

The characteristic-free rank-puncturing lower is `L≥2n−c`, as proved in [the carrier theorem](CARRIER.md). Over F2 and for any exact wrapper with integer split coefficients, the excess `d` satisfies

    4t(1−t/q) ≤ 18d² + (20t/q + 8b−2)d + 8bt/q.              (1)

In particular, whenever `t=q/2`,

    q ≤ 18d²+16d+4.                                          (2)

The rational exact optimum at this width is `2n−c`. An integer or binary wrapper needs at least `sqrt(q/18)−1` more copies. The gap grows exponentially in the number of sectors and holds for every integer `c≥0`. It does not assume disjoint recovery sets, systematic first maps, or a particular form of the two-sided maps. The proof is elementary: a second rank-puncturing argument controls the entire binary weight spectrum, then Parseval converts that control into a copy-count lower.

At `d=0`, (1) shows that only the residues `0,q−2,q−1` can attain the rounded characteristic-free lower. The integer constructions for those residues are in the carrier theorem. Away from both endpoints the excess in (1) grows at least on the order of the square root of the nearer endpoint distance. This is a lower bound, not a matching integer upper across all residues.

## 1. Weight accounting

For sector h the exact scalar slice identity is

    P_h diag(ell_i(x)) Q_h = x_h I_n.

Delete first forms that are identically zero. We discuss the actual number L of nonzero slots; restoring unused slots only increases the integer right side of (1). In F2 each first form is a nonzero linear functional on F2^M. Write m(a) for the number of occurrences of a, put m(0)=0, and let w(x) count the nonzero values at x. For x≠0, choose h with x_h=1. The slice of rank n implies w(x)≥n. Define e(x)=w(x)−n there and e(0)=0. Every nonzero linear form is live on q inputs. Thus

    E := Σ_(x≠0) e(x) = q L−(2q−1)n = qd+t.

For any nonzero a, summing binary characters in the active-count formula gives

    m(a) = c−d + (2/q) Σ_(x:a(x)=1) e(x).

In particular, m(a)≤c+d+b since E=qd+t, m(a) is integral, and b=floor(2t/q).

## 2. A second puncture bounds all upper weight excesses

Fix target h and write a_h=m(x_h) for the number of pure h forms. The mean of e in the halfspace x_h=1 is (a_h−c+d)/2≤d+1/2. Pick one u in this halfspace with δ=e(u)≤d. Let S contain its live slots; |S|=n+δ. The h-slice at u has full rank n, so each of the left and right factors restricted to S has rank n.

Now take a generic nuisance v_0 with x_h(v_0)=0. It can be chosen over an infinite extension without changing any of the binary counts. Every nonpure first form is nonzero at v_0. Within S remove the a_h pure slots. Each restricted factor loses at most a_h rank. Applying Sylvester across the n+δ−a_h remaining slots, with the nuisance diagonal invertible there, shows the contribution of the active bank at v_0 has rank at least n−δ−a_h. The h-output at v_0 is zero, so the inactive bank cancels that contribution. Both of its factor ranks are therefore at least n−δ−a_h.

The inactive bank has L−(n+δ)=n−c+d−δ slots, so each of its two factor ranks has deficiency at most d−c+a_h relative to its size. Removing any further slots cannot increase that deficiency. Consequently at any binary v with x_h(v)=0, if k_0 inactive and k_1 active slots are live, then

    k_0−2(d−c+a_h) ≤ rank(inactive contribution at v)
                    = rank(active contribution at v) ≤ k_1.

On binary inputs, w(u+v)−w(u)=k_0−k_1. Therefore e(u+v)≤d+2(d−c+a_h)≤5d+2b. Every nonzero x is in one of the halfspaces x_h=1, giving

    0 ≤ e(x) ≤ 5d+2b  for all x≠0.                         (3)

The equality of matrix ranks used above happens at the actual zero target slice. It does not assume anything about support disjointness, positivity, or the two factorizations being transposes.

## 3. Parseval on the integer multiplicities

Use real-valued characters of F2^M only as a counting device. Put g(0)=0 and g(a)=m(a)−c for nonzero a. Its sum is L−c(2q−1)=2t+d. Since g is integer valued, g(a)^2≥g(a) even where g is negative. The Fourier transform at a nonzero x is d−2e(x), as follows by subtracting the transform of the uniform c copies of every nonzero form. Parseval yields

    2q(2t+d)−(2t+d)² ≤ Σ_(x≠0) (d−2e(x))².

By (3), Σ e(x)^2≤(5d+2b) E. Substitution into the right-hand side gives

    Σ_(x≠0) (d−2e(x))²
      ≤ (2q−1)d² + (16d+8b)(qd+t).

Rearranging is (1). Reduction modulo 2 proves the native integral lower.

For the rational comparison, a full ordinary subset dictionary uses 2q−1 forms with all coefficients 0 or 1. It gives q channels per sector, one from the pure singleton and the rest from disjoint differences of subsets differing at that sector. Take c such dictionaries. Then use the q signed forms x_1+Σ_(j>1)s_j x_j for s_j∈{−1,1}. In sector h>1, flip sign h and take half the signed difference. In sector 1 flip all signs and take half the sum. These q/2 channels per sector give the width t=q/2 at exactly L=2n−c. They work in any field of odd characteristic and with ordered block multiplication. The lower at this count over Q is the all-field bound in the carrier theorem.

## Prior work and scope

[Griesmer's original binary bound](https://doi.org/10.1147/rd.45.0532) supplies constraints from minimum word weight. At the half step it allows length 2n−c, for example the dictionary with c full nonzero banks and one affine hyperplane of extra forms. That dictionary has e=q/2 at one word and e=0 elsewhere. Thus the Parseval proof needs the matrix rank step (3); minimum weight alone cannot prove it. The signed dictionary is an existing pairing construction, not a new coding claim. [Lü's polynomial separation](https://arxiv.org/abs/2610.18914) and [OpenAI's shared-leg separation, §3](https://github.com/openai/math/tree/main/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026) are Laurent comparisons. The result does not constrain their more general algorithms.

## Local exact replay

Run `set -o pipefail; shasum -c SHA256SUMS && python3 -B verify_gap.py | cmp - gap-replay.json`. The verifier needs only the standard library. It checks the rational signed half construction coefficientwise, confirms the native integer fixture for tested small divisible compositions, independently checks the rank-puncture and Fourier counts, and contrasts them against binary distance-tight affine dictionaries. Every check runs over exact integers or binary coefficient arrays.
