# Exact strict-linear S-unit tiling in every fixed odd label characteristic

**Separate analytic candidate, pending independent audit.** Fix an odd prime
p. For every sufficiently large \(m\), let \(Q=p^m\) and take the literal
one-shot affine incidence mask \(y=ax+b\) over label field \(\mathbb F_Q\).
There are fixed positive constants \(\alpha_p,\eta_p\) such that for every
\(w\le Q^{\alpha_p}\), over **every** associative unital data ring, there
is an exact circuit of \(Q^3+O(Q^{3-\eta_p})\) ordered paired data products
and \(O(Q^3)\) total scalar operations. No small subfield of the ambient
field is required. This is not a claim about label p growing with m, a
claim about efficient setup, or a full square matrix result. The binary
proof has explicit constants and a separate independent audit.

## 1. Degree-b places and common bounded inverse envelopes over Fp

Use the second García–Stichtenoth tower as in the binary note with
\(r_0=p^e,\ e=p^a,\ b=2e\), where a is a sufficiently large **fixed**
integer to be chosen as a function of p. Over \(\mathbb F_{r_0^2}\)
the translation group is W of dimension e over \(\mathbb F_p\);
constant Frobenius satisfies \(\sigma^e=-I\) on W, hence
\((\sigma+I)^e=0\). The stable complete flag descends to degree-p
refinements, and the same genus and DV argument gives jumps at most
\(p+o(1)\). A rational pole remains totally ramified and the full
constants over \(\mathbb F_p\). These are the identical refined
construction and degree-m existence arguments as the binary note.

The standard split starting parameters having nonzero trace give
\(r_0^2-r_0\) choices before excluding proper subfields of
\(\mathbb F_{p^{2e}}\). Their union is contained in the union of
subfields of degrees e and \(2e/p\), by the divisor list of \(2p^a\).
Thus the full-degree split starts number at least
\(r_0^2-2r_0-p^{2e/p}\). These alone force every lift to have degree b.
The quotient of split-place counts over enlarged constants by b gives
degree-b place supply per genus at least
\((r_0-3-o(1))/b\), unbounded as a increases.

Write \(J=p-1\). Let \(C_p=2\lceil16J\log_2 p\rceil\).
Choose \(N=C_p g\) degree-b places for the pool divisor \(\mathcal U\),
and leave \(R\ge C'_p g\) other degree-b roles, where \(C'_p\) can be
as large a fixed constant as needed by increasing a once. As before
partition the N/2-subsets by divisor class and choose any representative
sum \(D_0\) in the largest class. Discard constant functions and choose
one ratio \(s\) with that zero/pole divisor for each subset in the
class. The reciprocal \(r=1/s\) satisfies \(sr=1\) as functions and has
poles bounded by \(\mathcal U\), while poles of \(s\) are bounded by
\(D_0\). Distinct sums give distinct functions regardless of the choice
of constant scalar. The number \(L\) obeys
\[
 \log_p L \ge (32J-3)g-O_p(\log g),
\]
using \(|\operatorname{Jac}(F)(\mathbb F_p)|\le(1+\sqrt p)^{2g}<p^{3g}\)
and the central binomial lower bound.

## 2. Simultaneous projections, treating the new odd-prime degeneracy

Select \(n=g\) roles uniformly without replacement, and at each role
select independently \(J\) uniform linear functionals
\(\pi_j:\kappa(P)\to\mathbb F_p\) for \(j\in\mathbb F_p^\times\).
A type at one role is a vector
\(t=(t_j)_{j\ne0}\in\mathcal A=(\mathbb F_p)^J\). Accept s for a
type sequence if both \(s\) and \(1/s\) project to the prescribed
\(-t_j/j\) in each functional.

For a fixed nonconstant s, **do not** assume the two residues are
always compatible with every target, unlike the binary case.
Exclude in a probability lower bound the places where
\(s(P)^2\in\mathbb F_p^\times\); these are exactly where the two
nonzero residue vectors are linearly dependent. Each equation
\(s^2=\lambda\) with \(\lambda\in\mathbb F_p^\times\) has at most
N degree-b role zeros by pole divisor \(2D_0\), so there are at most
\(JN\) exceptional roles. At any other place single acceptance
probability is \(p^{-2J}\). With \(\epsilon_0=JN/(R-n)\),
the count \(Z_t\) of accepted units obeys
\(\mathbb E Z_t\ge L p^{-2Jn}(1-\epsilon_0)^n\).

The number of globally dependent ordered pairs
\(s,1/s,s',1/s'\) is \(O_p(L)\) by a quadratic in \(s'\) for each
relation, as before. For an independent pair each projective
nonzero coefficient relation has poles bounded by \(\mathcal U\),
so it vanishes at at most N roles. With at most
\(M_p=(p^4-1)/(p-1)\) such relations, a randomly chosen unused role
has four-vector dependence probability at most \(M_p N/(R-n)\).
At an independent role the pair accepts with probability
\(p^{-4J}\); replace the exceptional cost by at most one.
Sequential conditioning gives
\[
 \mathbb E Z_t^2\le C_p' L+L^2 p^{-4Jn}(1+\epsilon_1)^n,\qquad
          \epsilon_1=p^{4J} M_p N/(R-n).
\]
Here \(p^{4Jn}/L=o(1)\). By increasing the fixed role supply R/g,
both epsilons are arbitrarily small. For any chosen fixed positive
\(\epsilon\), the expectation of the fraction of all types
realized can thus be at least \(p^{-\epsilon n}/2\) for large n.

Use **full alphabet shattering**, not merely two alternatives per
coordinate. For alphabet size \(A_p=p^J\), the number of sequences
if no coordinate set of size d+1 is fully shattered is at most
\(\sum_{i=0}^d\binom ni(A_p-1)^{n-i}\). To prove this bound, remove
one coordinate, and count projected words at most \(A_p-1\)
times plus those with every extension. The first projection
retains the original shattering threshold, and the family of
fully extended projected words loses one in the threshold.
Induction yields the displayed bound. Choose a sufficiently
small fixed \(\gamma_p>0\) such that on \(0\le \gamma\le\gamma_p\)
\[
 H_2(\gamma)+(1-\gamma)\log_2(A_p-1)<\log_2 A_p
\]
with a fixed strict gap (continuity at zero). Then choose epsilon
small versus this gap, and R/g large enough as above. Expected
realized alphabet sequences exceed this bound for
\(d=\lfloor\gamma_p g\rfloor\) exponentially. Some samples thus
shatter \(n'=\lfloor\gamma_p g\rfloor\) roles, and we keep just
those roles and one reciprocal pair for every projected type.
At each retained role the \(J\) chosen linear forms are jointly
onto: all \(J\)-tuples \((-t_j/j)\) occur there. This is
deterministic-existence via finite enumeration, no setup bound.

## 3. Bank and literal transfer changes

Use \(B=(bn'+2g)P_\infty\), \(A=L(D_0+B)\),
\(X=L(\mathcal U+B)\), \(C=L(D_0+\mathcal U+2B)\);
the projection type map takes values in \((\mathbb F_p^J)^{n'}\).
Lift an Fp-linear code through the onto role evaluation by using
scalar residues \(v_i\in\mathbb F_p\). By the ordinary random
generator argument, take even \(d\le n'/32\) with \(d\ge n'/32-2\)
and minimum weight at least \(n'/4\) (up to integer rounding).
Indeed at most \(2^{n'}p^{n'/4}\) words have weight at most \(n'/4\),
so union-bounding \(p^d\) random nonzero words succeeds:
\(1-1/4-1/32-\log_p2>0\) for p at least three. In a concrete
field use integer floor radius; any fixed slack covers rounding.

The packet partition and tiling embeddings are exactly as in the
binary note with the usual signs, except use
\(h(v)=-v^2/2\) in the **label field only**. All its terms belong
to C, and \(s_t r_t=1\). The literal bank offset is now
\(e=(z-u)^2/2\), independent of source type and both packet
indices except their difference. At every role i where the
nonzero code symbol equals \(j\in\mathbb F_p^\times\), that role's
j-th residual block equals zero:
\[
 \sigma_{i,j}=t_{i,j}+j\,\pi_{i,j}(r_t)=t_{i,j}-t_{i,j}=0 .
\]
This choice of block is determined by the literal displacement;
it does not throw away types or pay for arbitrary subsets of
zero blocks. Hence each nonzero displacement sees at most a
fraction \(p^{-n'/4+O(1)}\) of all residual types. The signed
C892 tape is indexed by a field of order \(\sqrt k=p^{d/2}\)
and uses no data-ring division. With \(w\le p^{d/4}\) the bank
ratio (even with a redundant k factor) is at most
\[
       w^2 k^2 p^{-n'/4+O(1)} = p^{-\Omega(n')},
\]
and the share ratio is \(w/\sqrt k\le p^{-d/4}\).
Order of raw data operands has not changed.

As before all label spaces evaluate injectively at a degree-m
place once their divisor degrees are less than m. A sufficiently
large fixed \(F_p\) lets us take the first genus \(g\ge m/F_p\)
and have \(g\le(p+1)m/F_p\). Since q, the base-p log tile area,
is between two positive fixed multiples of g, and decoder log
saving is at least another positive fixed multiple of \(g\),
enlarge \(F_p\) to make \(q^2/(3m)\) smaller than half that
saving. Input-map gaps are still larger than the decoder gap;
their inner log is q minus one of \(\dim A,\dim X\) plus
\(\log_p w\). The fixed compact-aspect thin theorem now applies
verbatim to the identical tile columns. Both width and surplus
are positive powers of Q (constants depend on p), as claimed.
