# Refined prime-constant towers give width Q^(1/2500) in both characteristics 2 and 3

**Theorem (analytic; audit requested).** Fix \(p\in\{2,3\}\).
For every sufficiently large integer m let \(Q=p^m\). Over any
associative unital data ring, all \(Q^3\) prescribed line–point
outputs \(y=ax+b\) of width \(1\le w\le Q^{1/2500}\) admit an
ordinary exact signed-ternary circuit using \(Q^3+O(Q^{3-\eta})\)
ordered data products, e.g. some fixed \(\eta=1/30000\).
The label fields are independent of data characteristic. This
strengthens the C910 / RR-inverse constants for these two label
primes, not the degree scope. No claim about total additions,
a dense circuit, or best possible exponents. The proof uses
C910's inverse-fibre character lemma, and the same exact
projected-type routing audited previously. Its new ingredient
is a degree-p refinement of the descended tower.

## 1. Flags give one-degree-p stage at a time

Let \(r_0=p^e\) with \(e=p\) here (thus \(r_0=4,27\) in our
two cases), and \(s=r_0^2\). Use the second
[García–Stichtenoth tower](https://doi.org/10.1006/jnth.1996.0147)
defined over Fp by \(x_{i+1}^{r_0}+x_{i+1}=x_i^{r_0}/
(x_i^{r_0-1}+1)\). The simple-pole argument of C909 over Fp
works with step degree \(r_0\), making the pole rational of
order one and giving full constant field Fp. The base change
to \(F_s\) is the standard tower, with genus at most \(r_0^j\)
at original level j. Over \(F_s\), each step is Galois with
additive translation group
\[
             W=\{u\in F_s:u^{r_0}+u=0\},\qquad \dim_{F_p}W=e.
\]
Let \(\sigma(u)=u^p\). This automorphism of W satisfies
\(\sigma^e=-I\), by the defining equation of W. Since e=p,
\((\sigma+I)^e=\sigma^e+I=0\). A nilpotent operator has an
invariant complete flag over its ground field (take a line in
its kernel, apply induction to the quotient, then lift). Thus
W admits a complete flag of Fp-subspaces stable under constant
Frobenius.

Here is why its fixed fields descend: over an original Fp
level \(K_j\), the next level with constants \(F_s\) is a
Galois extension of degree \(r_0\cdot2e\), with group
\(W\rtimes\operatorname{Gal}(F_s/F_p)\).
Translations of \(x_{j+1}\) give W over \(K_j F_s\); the
independent constant automorphisms fix each displayed \(x_i\)
and act on W by \(\sigma\) (the original tower has full
constant field Fp). For a stable subspace \(H\le W\), the
subgroup \(H\rtimes\operatorname{Gal}(F_s/F_p)\) fixes a field
between \(K_j\) and its original next Fp level. Along the flag
in reverse order, these fields increase by exact degree p at
each step. Above the base pole they retain a rational place, so
there are no added constants. This is a chain of intermediate
fields, not a claim that the original \(F_p\)-tower steps are
Galois themselves.

At an intermediate h steps beyond original level j,
\(0\le h\le e\), the genus satisfies
\[
                        g_{j,h}\le r_0^j p^h+1 .
\]
Indeed the remaining degree to the original next level is
\(p^{e-h}\); Hurwitz gives \(g_{j,h}-1\le(g_{j+1}-1)/p^{e-h}\)
and \(g_{j+1}\le r_0^{j+1}\).
Also over \(F_s\), the \(r_0^2-r_0\) starting x1-values with
nonzero trace to \(F_{r_0}\) split completely: the recursion
right side is norm divided by trace in \(F_{r_0}^*\), and each
trace fibre has \(r_0\) distinct preimages again of nonzero
trace. This property passes to every intermediate level, giving
at least \((r_0-1)r_0^j p^h\) rational places over \(F_s\).
Together with the
[Drinfeld–Vlăduţ upper bound](https://doi.org/10.1007/BF01083182),
their rational-place-to-genus ratio tends to \(r_0-1\).
Thus the next refined genus is at most \((p+o(1))g\): the next
degree-p step gives at most p times the rational places and
the two ratios tend to the same positive constant. Use the
simple eventually valid upper ratio \(p+1/4\). Genera tend to
infinity and are increasing eventually by Hurwitz. A
degree-m place E exists whenever the chosen genus is \(O(m)\)
by the Hasse–Weil proper-divisor argument from C909 §1.

## 2. Binary labels

Here \(F_s=F_{16}\). All 12 starting x1-values outside F4 have
nonzero trace to F4 and full degree four over F2. They give
\(3\,4^{j-1}2^h\) distinct degree-four places on the refined
level: the stated splitting count over F16 is divided by four
because the first coordinate alone forces the full Frobenius
orbit. This is at least \((3/4-o(1))g\). For each large m take
the largest refined level with \(g\le m/35\). Then
\(g>4m/315\) eventually by the upper genus jump \(9/4\).
Take \(n=\lfloor.7g\rfloor\) degree-four places and use the same
A,B as C910 §2:
\[
    B=(4n+2g-1)P_\infty,\quad A=(m-1)P_\infty-B.
\]
The complete evaluation at these places is surjective on A
and B, by subtracting degree \(4n\), and E-evaluation injects
\(L(A+B)\). The common affine inverse-fibre codimension is
\(c=8n+3g-1\le8.6g-1 < m/4-\Omega(g)\), using
\(m\ge35g\). Thus the C910 Kloosterman lemma supplies a solution
\(s,s^{-1}\) for each projected type, with precisely the same
Riemann–Roch literal multiplication identities.

Use a binary code of even dimension \(d=2\lfloor n/20\rfloor\)
and distance \(\lceil .3n\rceil\). Greedy GV applies since
\(1-H_2(.3)=.11870\ldots>.1\). Zero-type density is at most
\(2^{-(1.2-H_2(.3))n+O(1)}\); the loss is
\(1.2-H_2(.3)=.31870\ldots>.3\). With the no-division affine
intercept and offset pool size \(\le k^2\), the bank relative
price is at most \(k^3\) times that density, hence
\(2^{-(.01870\ldots)n+O(1)}\). The private tape is valid since
\[
  \log_2\sqrt k=d/2\ge .035g-O(1)>m/2250-O(1),
\]
and its excess for w≤\(2^{m/2500}\) decays with log-base-2
exponent at least \(m(1/2250-1/2500)-O(1)>m/30000\)
eventually.

## 3. Ternary labels

Here \(F_s=F_{729}\). There are at least 670 starting x1-values
of full degree six and nonzero trace to F27: excluding F27
and the trace kernel rules out \(27+27-1=53\) values, leaving
676; excluding the additional proper subfield F9 rules out at
most six more. These give at least \(670\cdot27^{j-1}3^h/6\)
degree-six places. Its ratio to genus is at least
\(670/(6\cdot27)-o(1)>4.13-o(1)\).
Take the largest refined level with \(g\le m/208\), hence
\(g>m/676\) by the genus jump \(13/4\). Choose \(n=2g\)
and two distinct degree-six places per ordinary code coordinate,
labeled by the two nonzero ternary roles. Their total degree is
\(24g\), so use \(B=(26g-1)P_\infty\),
\(A=(m-1)P_\infty-B\). Again surjectivity/injection hold by
the dimension drops, and the inverse-fibre codimension is
\(24g\cdot2+3g-1=51g-1<m/4-\Omega(g)\) since \(m\ge208g\).

Use a ternary code of even dimension \(d=2\lfloor .15n\rfloor\)
and distance \(\lceil n/4\rceil\). GV applies because
\(1-H_3(1/4)>.3\). The probability of the indicated zero role
at one specified place is \(1/729\), hence the type density
bound is \(2^n(2/729)^{n/4}=3^{-\rho n}\) with
\(\rho=1.5-1.25\log_3 2>.71\). The symmetric odd-label intercept
of RR-INVERSE-FIBER-ALL-TERNARY-AFFINE-MASK.md remains valid,
so the offset pool has size \(\le k/2\), not \(k^2\).
Consequently the bank relative price is at most \(k^2\) times
that density, with exponent \(2d-\rho n\le-.11n\).
The private tape holds uniformly since
\[
  \log_3\sqrt{k}=d/2\ge .3g-O(1) >
             {.3\over676}m-O(1)>m/2500+\Omega(m).
\]
The strict difference is >\(m/30000\) eventually. Both cases
partition the same physical incidence graph; the quadratic or
nonsymmetric intercept choice is label-only.

## Scope

All prime-label exponents m are allowed once large, regardless
of divisibility by 2, 4, or 6. The proof uses intermediate
field degrees only for choosing a tower genus; the separate
residue place E still has exactly the desired degree m.
Neither rate estimate depends on empirical small fields.
The two refinements are optional: the previous proofs are
valid fallback constants if a refinement issue is found.
