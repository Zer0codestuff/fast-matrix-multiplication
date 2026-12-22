# Independent arm projections simplify the inverse palette (separate delta)

In an incidence tile with left scalar label \(a\in A\) and right
scalar label \(x\in X\), the type can be \(\pi_X(x)-\pi_A(a)\)
with **independent** projections on the two arms. We only need
\(\pi_A(s_tv)=\pi_X(r_tv)\) for the displacement subspace \(V\).
Indeed the packet partition and residual type depend on those
paired increments, not on equality of two maps on all function
values. This separates the same-type probability calculation from
any simultaneous dependency of \(s,1/s,s',1/s'\) inside one field.
The envelopes, reciprocal identity, local multiplication, tiling,
and thin compiler are entirely unchanged. This note gives a
separate stronger binary parameter option and simplifies the odd
proof; the preceding audits of the original binary proof stand
regardless of this alternative.

## 1. Independent-projection shattering lemma

Let a pool consist of N places of some equal degree b on a function
field over a fixed prime field \(\mathbb F_p\). Take a collection
\(\mathscr S\) of L distinct functions with principal divisors
\(E_s-D_0\) where \(E_s,D_0\) are different selected half-pool sums.
No two are scalar multiples. Then as before \(s,r_s=1/s\) are
regular and nonzero at every unused role, both have poles bounded
by the original two envelopes, and \(sr_s=1\).

Pick n fresh role places uniformly without replacement from R
options. At every role pick independent, uniform binary/p-ary
linear functionals \(\pi_{A,j}\), \(\pi_{X,j}\) for \(J\) channels
(\(J=1\) binary, \(J=p-1\) odd). The permitted target for one
channel on both sides is the same scalar \(c_j(t)\), with
\(c_j(t)=t\) in binary, \(c_j(t)=-t_j/j\) for odd p.
For a fixed function s and fixed type sequence t, acceptance has
probability exactly \(p^{-2Jn}\): both role residues are
nonzero and observed by independent functionals. No exceptional
self-inverse case is needed, even odd.

For distinct s,s' and a fixed role, the two left residues are
dependent exactly when \(s'(P)=\lambda s(P)\) for a nonzero
\(\lambda\in\mathbb F_p\); this is also exactly when the two
right reciprocal residues are dependent. For each \(\lambda\),
\(s'-\lambda s\) is nonzero (distinct divisors) and has its
poles bounded by the **common** \(D_0\), of degree bN/2.
So at most N/2 unused roles can yield that ratio. For a generic
role and fixed target pair t the two units simultaneously accept
with probability \(p^{-4J}\). On dependent roles the cost is at
most \(p^{-2J}\). It follows immediately that
\[
  \Pr(Z_t>0)\ \ge\
   \big[L^{-1}p^{2Jn}+(1+\epsilon_1)^n\big]^{-1},
   \quad
   \epsilon_1=\frac{(p^{2J}-1)(p-1)N}{2(R-n)}.
\]
Repeated conditioning is harmless as the numerator bound on bad
roles applies after discarding all previously sampled places.
Choose R/g sufficiently large and N/g large enough, both fixed,
to get exponentially many realized alphabet sequences. The same
Sauer–Shelah bounds as the binary or odd note finish the palette.

There is also a sharper **aggregate-type** bound. A single function
is accepted for some type with probability \(p^{-Jn}\) (the two
independent projected values must agree). A generic pair accepts
with a common type with probability \(p^{-3J}\) per role.
At a role with ratio \(\lambda=1\), this rises to \(p^{-J}\).
At a ratio \(\lambda\ne1\), every common channel value must be
zero, and the probability is \(p^{-2J}\). Therefore
\[
  \mathbb E|\{t:Z_t>0\}|
      \ge \frac{p^{Jn}}{p^{2Jn}/L+(1+\epsilon_2)^n},
  \qquad
  \epsilon_2=\frac{N}{2(R-n)}
       [(p^{2J}-1)+(p-2)(p^J-1)] .
\]
This follows by global Cauchy–Schwarz exactly as in the
aggregate-second-moment note. Importantly, the binary formula is
just \(\epsilon_2=3N/[2(R-n)]\), not the sum over seven checks.
The diagonal pairs are counted exactly by the single-unit probability.
Both bounds permit choosing a concrete fixed matrix of linear
projection maps before seeing any data. Full shattering also ensures
that on each arm separately the \(J\) channel projections are jointly
onto.

## 2. Conservative binary refinement with the separated shared decoder

As in the original binary proof choose \(b=32\), use \(N=20g\)
supply places, \(R=1980g\) other places, \(n=\lfloor8.7g\rfloor\).
The class bound gives \(L\ge 2^{17.45g-O(\log g)}\).
Then \(2^{2n}/L=o(1)\), and
\(\log_2(1+30/1971.3)<.022\).
Since \(H_2(.4)<.972\), choose \(n'=\lfloor .4n\rfloor\)
fully shattered roles; \(n'\ge3.48g-O(1)\).
Everything after shattering is literal: in the binary code
multiplying the residue scalar code bit by \(s_t\) on the A arm,
and by \(r_t\) on the X arm, yields the same projected bit t
times the code bit. Type and forced-zero bank proofs continue
using \(\pi_X(r_t\delta)\).

For output linear arithmetic use the two fixed pregate calls,
the tile bank decoder, and the separate matching shared decoder as
in RR-SUNIT-PALETTE-STRICT-LINEAR-AGGREGATE-SECOND-MOMENT.md.
Choose even \(d\le .091 n'\), take \(w\le2^{.043n'}\).
The systematic bank log saving is at least \(.20n'\):
\(.091+.086+.909\log_2(3/4)<-.20\).
The matching shared log saving is at least \(.0024n'\) for large
n', because \(.091/2-.043=.0025\). Both fixed maps are the same
as in the binary proof, just with independently projected type
labels (all input/order assertions remain unchanged).
The total tile log size \(q\) is at most \(2371g\) for large g
since \(3b(20g)+4bn'+5g+3\le(1920+445.44+5)g+3\).
At \(F=8\cdot10^6\), \(q^2/(3m)<.493g\); this is below the
tile bank margin \(.20n'\ge .696g-O(1)\). The matching decoder
cutoff loss is negligible relative to \(.0024n'\) by the same
normalized fixed-aspect argument. Thus, for example,
\(w\le Q^{10^{-8}}\) and paired excess \(O(Q^{3-10^{-9}})\)
fit over every sufficiently large binary degree and every data
ring with the strict \(O(Q^3)\) full arithmetic. One can state
wider constants, but the simpler proof is the main point.
The exact oracle tapes and offset bound are unchanged; this is
an unannounced alternative to the audited binary constants.

## 3. Odd type scope

For p odd use the same \((p-1)\) independent outputs per retained
role as in the odd-label addendum, now with separate functions on
A and X. Joint equality verifies the same nonzero-symbol
forced-zero block: for \(\delta_i=j\ne0\),
\(\pi_{X,j}(r_t\delta_i)=-t_{i,j}\). The bank offset remains
\(\delta^2/2\), because \(sr=1\) literally. The simpler projected
probability estimates in Section 1 remove the exceptional loci
\(s^2\in\mathbb F_p^\times\); they are not needed because the
two arms are evaluated by independent random functionals.
The full-alphabet Sauer argument, role-field supply and compact
fixed-aspect strict-linear stage transfer unchanged.
