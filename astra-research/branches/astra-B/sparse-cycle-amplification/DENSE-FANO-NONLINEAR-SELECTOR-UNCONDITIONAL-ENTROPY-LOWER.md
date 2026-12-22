# Unconditional Fano-role entropy bound, strict at the Shannon endpoint

Internal. In the exact nonlinear-selector setting of C953/C954,
let \(G=\mathbb F_2^L\), \(N=|G|\), and take arbitrary
\(h_t:\mathbb F_2^3\to G\) linear in the three role bits for each t,
with no dependence restriction on t. For every nonzero role a
put \(S_a=\{t+h_t(a):t\in G\}\). Then
\[
  \prod_{a\ne0}|S_a|\cdot\min_{a\ne0}|S_a|\ \ge\ N^3 .
\]
In particular, for \(N>1\) the unconditional support-product
bound is **strictly** \(\prod |S_a|>N^{21/8}\), improving the
Fano-line entropy bound \(N^{7/3}\). This still does not prove
the conjectural exponent 3, which holds in C's exhaustive small
dimensions and asymptotically under the prior doubling hypotheses.
No doubling, exact palette injectivity, or linear exponents in t
are needed here. If one role has much smaller support than the rest,
the first inequality can be stronger than the uniform exponent.

Let \(T\) be uniform in G, \(Z_a=T+h_T(a)\), and let
\(H\) denote entropy in bits. Fix a role a, put \(U_a=T+Z_a\),
and partition the six other roles into the three pairs
\(\{b,b+a\},\{c,c+a\},\{b+c,b+c+a\}\) for a basis a,b,c.
In every pair the sum of its two values is \(U_a\), and the
pair is recovered from one member and \(U_a\). The three
listed representatives satisfy \(Z_b+Z_c+Z_{b+c}=T\).
Thus the sum of joint pair entropies, bounded above by the
sum of all six singleton entropies, is
\[
   3H(U_a)+\sum_{d\in\{b,c,b+c\}}H(Z_d\mid U_a)
       \ \ge\ 3H(U_a)+H(T\mid U_a)
       \ =\ 3L-2H(T\mid U_a).
\]
Here \(U_a\) is a function of T and the three representatives
recover T even conditionally. Since \(T=U_a+Z_a\),
\(H(T\mid U_a)=H(Z_a\mid U_a)\le H(Z_a)\).
Adding \(H(Z_a)\) gives \(\sum H(Z_d)\ge3L-H(Z_a)\) for
every a. Then \(\sum H(Z_d)+\min H(Z_d)\ge3L\) and
\(\min H(Z_d)\le\sum H(Z_d)/7\), giving the two bounds.

For strictness, suppose the entropy sum attained \(21L/8\).
All seven singleton entropies would be equal. Then for **every** a,
all inequalities above are equalities, and in particular
\(Z_a\) is independent of \(U_a\), while every paired
\(Z_b,Z_{b+a}\) is independent. Since a is arbitrary, all
distinct \(Z_b,Z_c\) are pairwise independent. For a character
\(\chi\) of G write \(s_a=\mathbb E\chi(Z_a)\),
\(u_a=\mathbb E\chi(U_a)\). At a nontrivial character,
\(s_a u_a=\mathbb E\chi(T)=0\) by independence,
and \(s_b s_c=u_{b+c}\) for *all* distinct role pairs by their
independence and sum identity. If two \(s_b,s_c\) are nonzero,
then \(u_{b+c}\ne0\); the other two pairs summing to \(b+c\)
also have both coefficients nonzero. Six roles then have
nonzero s, and include a Fano triple \(i,j,i+j\)
(e.g. among those six, for any i at most two other labels
fail to produce a third in this set). Its product contradicts
\(s_i s_j s_{i+j}=u_{i+j}s_{i+j}=0\). Thus at most one s
is nonzero at every nontrivial character, so every u vanishes
there. All \(U_a\) would be uniform, hence \(H(U_a)=L\),
where equality above requires \(H(U_a)=5L/8\). Contradiction
for \(L>0\). In particular there is no equality in the
support-product lower either. No uniform gap in the exponent
is inferred from this exact strictness.

## Shannon-program check (not needed for the proof)

Take the entropy of each span in the form space of
\((T,U_1,U_2,U_4)\) over \(\mathbb F_2\), identify the orbits
of the action \(\mathrm{GL}_3(\mathbb F_2)\) on role labels, and
set every span containing T to entropy L. After dividing by L
there are six free entries: U singleton \(u\); Z singleton h;
rank-two kernel plane \(D\); generic two-Z rank-two plane a;
full U hyperplane C; mixed Z-cap hyperplane b. Symmetrizing
an entropy vector over the group preserves inequalities and
objective. Exact dual certificate for \(h\ge3/8\) is:
\[
\begin{aligned}
 u+h&\ge1 &&\text{(submod on a paired sum and its role)}\\
 2h&\ge a &&\text{(subadditivity)}\\
 2a&\ge b+u &&\text{(two Z-pair spans sharing a U line)}\\
 2b&\ge1+a &&\text{(two distinct mixed cap spans)} .
\end{aligned}
\]
Multiply the inequalities by \(1/4,3/8,1/4,1/8\)
respectively and add. The six-slot profile
\((u,h,D,a,C,b)=(5/8,3/8,7/8,3/4,1,7/8)\)
passes all Shannon lattice inequalities and all instances of
[Zhang–Yeung's inequality](https://www.cs.cornell.edu/courses/cs783/2007fa/papers/ZYnonShannon.pdf)
on singleton forms. This is a feasible entropy *relaxation*,
not an actual distribution; the Fourier equality proof is
outside this Shannon relaxation.

## A dimension-recursive unconditional extension

The entropy argument did not require a uniform T until the strictness
discussion. In dimension \(d\), for any distribution of T write \(n_d=2^d-1\),
\(m_d=2^{d-1}-1\), and define
\[
 c_2=1,\qquad
 c_d=\frac{n_d m_d}{n_d+m_d-c_{d-1}-1}\quad(d\ge3).
\]
Then \(\sum_{\lambda\ne0}H(Z_\lambda)\ge c_d H(T)\).
Indeed pair on any fixed role a, take the \(m_d\) nontrivial
cosets of its line, and choose their representatives in a
complementary \(d-1\) space. Each pair carries \(U_a=T+Z_a\)
and a representative. Conditional on \(U_a\), the role
variables in that complementary space still constitute the
same selector model for the conditional distribution of T;
induction can be applied and averaged. Therefore the
non-a entropy sum is at least
\(m_dH(U_a)+c_{d-1}H(T\mid U_a)\).
As \(H(T\mid U_a)\le H(Z_a)\), the total is at least
\(m_dH(T)-(m_d-c_{d-1}-1)H(Z_a)\).
This coefficient is nonnegative inside the subtraction
(inductively \(c_{d-1}\le 2^{d-2}-1\)), so take a of least
singleton entropy and rearrange to obtain \(c_d\).
The base \(d=2\) is the three-role sum T.

For instance \(c_3=21/8,\ c_4=40/7\), improving the all-Fano-lines
coefficient \(n_d/3\) for each d≥3. In the support problem with
uniform T this is a product lower over all nonzero roles,
but not the linear-simplex coefficient \(m_d\). The limit of
\(c_d/m_d\) is \(3-\sqrt5\): in the balanced normalized recurrence
the factor \(m_{d-1}/m_d\to1/2\), \(n_d/m_d\to2\);
thus the update tends uniformly on [0,1] to
\(x\mapsto2/(3-x/2)\), a strict contraction there with that fixed
point. This recursive limit is a property of the bound, not a
claim that it is sharp.
