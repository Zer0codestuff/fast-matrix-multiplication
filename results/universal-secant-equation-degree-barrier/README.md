# A quadratic rank-degree lower bound for all equations of three-tensor secants

**Theorem, 28 December 2026.** Characteristic zero. This concerns the *smallest degree of any nonzero equation* (not the degree of the variety, not the largest degree needed to define it, not just determinants, and not a new numerical lower bound on the matrix-multiplication exponent).

## Result

Let $V_i$ be finite-dimensional complex vector spaces, $V=\bigotimes_{i=1}^{\ell}V_i$, and let $X$ be the Segre variety of their pure tensors. Write $\sigma_r$ for the affine cone of the $r$-th secant, and $\alpha_r=\min\{k:I(\sigma_r)_k\ne0\}$, with $\alpha_r=\infty$ if the ideal is zero.

For every **three-tensor** format with all dimensions at most $d$, and every $1\le r\le d^2$,
$$
 I(\sigma_r)_k=0 \qquad(0\le k\le\lfloor r^2/(64d)\rfloor),
 \qquad \alpha_r>\lfloor r^2/(64d)\rfloor .
$$
The usual bound $\alpha_r\ge r+1$ also holds. In particular for the balanced three-tensor format and any fixed $0<\varepsilon<1/3$, the first nonzero secant equation at $r=\lfloor\varepsilon d^2\rfloor$ has **degree $\Theta_\varepsilon(d^3)$**. This sharp dense-rank order is lower and upper, for arbitrary equations and arbitrary cancellation. For example, at the matrix-multiplication rank scale $d=n^2,r\asymp n^{9/4}$, every nonzero general secant equation has degree at least order $n^{5/2}$. The latter is a barrier on degree, not on straight-line evaluation time.

We prove an exact stronger underlying polynomial-line theorem for every tensor order and every block size, followed by adaptive cluster extraction. The proof uses a grouped symmetric-group branching estimate; replacing it by a transposition estimate using the whole grouped dimension would lose the theorem.

## 1. Polynomial equations as simultaneous cluster kernels

Work over $\mathbb C$, with arbitrary Hermitian inner products on $H_i=V_i^*$. A degree-$k$ homogeneous polynomial $f$ has a unique symmetric $k$-linear polarization, represented by a vector $F$ in $\bigotimes_i H_i^{\otimes k}$ invariant under simultaneous permutations of the $k$ slots. The invertible tensor-factor regrouping here is between physical sites $i$ and copy slots. A nonzero polynomial corresponds to $F\ne0$.

For a set $S$ of slots, $P_S^{(i)}$ denotes averaging all permutations of those slots in site $i$, with identity on every other slot/site. These are orthogonal projections. Write $P_S=\prod_i P_S^{(i)}$. For any partition $S_1,\ldots,S_b$ of the slots, the range of $\prod_t P_{S_t}$ is spanned by the tensors with, in each group $S_t$, the very same pure tensor $v_t=\bigotimes_i v_{it}$ in every slot (using the natural dual pairing; symmetric powers are spanned by powers of vectors in characteristic zero).
Consequently $\prod_t P_{S_t}F\ne0$ implies a nonzero polarized value with at most $b$ distinct pure tensors. The coefficient of $z_1^{|S_1|}\cdots z_b^{|S_b|}$ in $f(\sum_t z_t v_t)$ is that value times the nonzero multinomial coefficient. Thus $f$ cannot vanish on $\sigma_b$. Conversely, vanishing on $\sigma_b$ annihilates all such cluster projections with at most $b$ groups. This equivalence is about the complete homogeneous equation space, not a prescribed expression family.

The same projections can act on a subset of slots with *arbitrary ancillary vector space*, as long as the vector starts invariant under their simultaneous permutations. The ancillary space need not have any symmetry.

## 2. Grouped Jucys–Murphy inequality

Let $G,K$ be complex Hilbert spaces, and let $\psi$ be in
$$
 G_0\otimes(G\otimes K)^{\otimes L}\otimes E,
 \qquad G_0\simeq G,
$$
invariant under simultaneously permuting the $G$ and $K$ tail slots $1,\ldots,L$. There is no assumption on $E$ or on entanglement with $G_0$. Let $U_j$ swap $G_0$ and tail $G_j$, leaving all $K$'s and $E$ alone. Then
$$
 \left\langle\psi,\sum_{j=1}^L U_j\psi\right\rangle\ge
 -\min(\dim G,\dim K)\|\psi\|^2. \tag{1}
$$

Proof: by Schur–Weyl duality, the $S_L$ types on $G^{\otimes L}$ and $K^{\otimes L}$ are indexed by partitions with at most (dim G) and (dim K) rows respectively. A simultaneous invariant can only pair identical types, since the irreducible symmetric-group representations are self-dual and inequivalent types have no invariant pairing. This remains true with arbitrary ancillary factors. Thus in the $G$ tail, $\psi$ lies in the sum of isotypic subspaces indexed by $\lambda\vdash L$ of height at most $D=\min(\dim G,\dim K)$.

Regroup $G_0\otimes G^{\otimes L}$ as a representation of $S_{L+1}$, with distinguished letter $0$ last in the subgroup chain. The sum of the $L$ transpositions $(0,j)$ commutes with the tail action: it equals the difference of the two central transposition class sums for $S_{L+1}$ and $S_L$. On a branching component $\lambda\nearrow\mu$ it acts by the content of the added box, by the classical Young branching rule and transposition class-sum/content formula. The row of that box is at most $\ell(\lambda)+1$, and its column is at least one, so its content is at least $-\ell(\lambda)\ge-D$. Orthogonal decomposition over the complex numbers proves (1), including ancillary factors.

Crucially $K$ can be one-dimensional, giving (-1), even if $G$ has arbitrarily large dimension.

## 3. Growth of a symmetrized cluster of copies

For each nonempty subset of physical sites $I\subseteq[\ell]$, define
$$
 D_I=\min\left(\prod_{i\in I}d_i,\prod_{i\notin I}d_i\right),
 \quad d_i=\dim H_i;
 \qquad D_{[\ell]}=1.
$$
Let
$$
 B(a)=a+\sum_{\emptyset\ne I\subseteq[\ell]} a^{|I|}D_I,
 \quad B(0)=0.
$$
For $p$ active slots, a nonzero vector invariant under simultaneous permutations of these slots, and any integer $m\ge1$ satisfying (p>B(m-1)), **some $m$-slot all-site symmetrization is nonzero**.

Start with an arbitrary single slot (identity projection). Suppose $S$ of size $a$ is already symmetrized and $\psi=P_SF\ne0$. More generally $F$ may have arbitrary ancillary registers, but is diagonal-invariant on the active slots. There are (L=p-a) unused slots. The vector $\psi$ is invariant under simultaneous permutations of this tail, because $P_S$ acts only on $S$. It is separately symmetric on the sites of $S$.

For a tail slot $j$, the full permutation group of $S\cup\{j\}$ has left coset representatives of the subgroup fixing $j$ given by identity and the $a$ transpositions ($s,j$), (s\in S). Thus on $\psi$,
$$
 P_{S\cup\{j\}}\psi=
 \frac{1}{(a+1)^\ell}
 \sum_{(s_1,\ldots,s_\ell)\in(S\cup\{*\})^\ell}
 \left(\prod_{i:s_i\ne *} U_{s_i,j}^{(i)}\right)\psi, \tag{2}
$$
where $*$ means identity and $U_{s_i,j}^{(i)}$ is the site-$i$ swap. Since $P_{S\cup\{j\}}$ is a projection, its expectation equals its squared output norm.

Fix one term of (2) and let $I$ be the moved sites. If $I\ne\emptyset$, group the one chosen physical factor $H_i$ at each position $s_i$ into the distinguished register (G_0=\bigotimes_{i\in I}H_i). The positions $s_i$ need *not* be equal; the selected physical factors are distinct because their sites are distinct. Regroup each tail copy into (G=\bigotimes_{i\in I}H_i) and $K=\bigotimes_{i\notin I}H_i$. The product of swaps in (2) is literally the $G_0,G_j$ swap, no other action. The other physical factors of $S$, and every previously separated slot, are the ancillary $E$ in (1). The tail's diagonal symmetry is exactly the hypothesis of (1). Hence averaging the term over all tail $j$ gives expectation at least $-D_I\|\psi\|^2/L$. The empty term has expectation $\|\psi\|^2$, and there are exactly $a^{|I|}$ choices with moved set $I$. Summing:
$$
 \frac1L\sum_{j\notin S}\|P_{S\cup\{j\}}\psi\|^2
 \ge \frac{\|\psi\|^2}{(a+1)^\ell}
 \left(1-\frac{\sum_{I\ne\emptyset}a^{|I|}D_I}{L}\right). \tag{3}
$$
This is strictly positive when $p>B(a)$. Also $P_{S\cup\{j\}}P_S=P_{S\cup\{j\}}$, since the bigger symmetric subspace is contained in the smaller. Since $B(a)$ is increasing on nonnegative integers, the condition $p>B(m-1)$ allows every growth step through size $m$. This proves the claim without any assumption of independent coordinates, generic coefficients, or noncancellation of individual monomials.

### Artinian pure-power ideal and affine lines

Let $J_m\subset\operatorname{Sym}(V)$ be the homogeneous ideal generated by the $m$-th powers of all pure tensors (v\in V) (viewed as linear forms on the dual). Its degree-$p$ orthogonal annihilator is exactly the polarized functionals $F$ annihilated by all $m$-slot projections, since the remaining slots range arbitrarily and pure powers span the local symmetric factors. Thus
$$
(\operatorname{Sym}(V)/J_m)_p=0\quad\text{for all }p>B(m-1).
$$
Equivalently any nonzero polynomial whose restriction to every affine line in a pure tensor direction has univariate degree at most (m-1) has total degree at most (B(m-1)): the directional derivative of order $m$ annihilates every homogeneous component if it annihilates the polynomial, and is precisely the foregoing polarized condition. This includes arbitrary coefficients and all polynomial degrees in characteristic zero.

For three sites, if $D_i=\min(d_i,d_jd_k)$, then
$$
 B(a)=a+(a+a^2)(D_1+D_2+D_3)+a^3
 \le a+3d a(a+1)+a^3. \tag{4}
$$
Using $D_{[3]}=1$ instead of $d$ is essential for the following quantitative regime.

## 4. Adaptive clustering, quadratic degree lower bound

After finding a nonzero $m$-slot projection in a vector with $p$ active slots, mark that cluster as done and keep the resulting vector. All remaining (p-m) slots retain diagonal permutation invariance, since the projection operated on removed slots. The earlier projections commute with any subsequent projections on disjoint sets. Thus repeat, with a different block length at each step. Termination yields a nonzero product of all final cluster projections. Section 1 implies that a nonzero $f$ cannot vanish on the secant indexed by their number.

For three sites and $1\le p\le k\le d^3$, use
$$
 a=\left\lfloor\sqrt{p/(16d)}\right\rfloor,
 \quad m=a+1.
$$
When (a=0) the cluster of one slot imposes nothing. Otherwise $a\le d/4$, $a+1\le2a$, and $a\le da^2$, so (4) gives
$$
 B(a)\le a+6da^2+a^3\le (29/4)da^2\le29p/64<p .
$$
The construction is therefore valid. Also $m\le p$ and $m>\sqrt{p/(16d)}$; the latter follows from the floor plus one even at exact squares. Each step reduces the potential $\sqrt p$ by
$$
 \sqrt p-\sqrt{p-m}=\frac{m}{\sqrt p+\sqrt{p-m}}
 \ge\frac{m}{2\sqrt p}>\frac{1}{8\sqrt d}.
$$
Thus the number of clusters is at most $8\sqrt{kd}$ (indeed strictly smaller for (k>0)). Every nonzero degree-$k$ polynomial with $k\le d^3$ has a nonzero polarized witness using at most $8\sqrt{kd}$ labels. For $r\le d^2$, if $k\le\lfloor r^2/(64d)\rfloor\$, then $k\le d^3$ and the number of labels is at most $r$. No such equation exists. For (k=0) this is immediate. The usual trivial witness with $k$ singletons also gives the independent bound $\alpha_r\ge r+1$.

The adaptive decreasing block size gives the quadratic bound: the preceding fixed-threshold method with one fixed block size and a flat unused tail gives a weaker exponent in $r/d$.

### General order

The exact threshold $B(a)$ and adaptive rule of section 4 are valid for every fixed order. For an explicit general-order expression, set $D=\max_{I\ne\emptyset}D_I\ge1$ and assume $\ell\ge3$, $k\le D^\ell$. Define $C_\ell=2^{\ell+1}$ and at $p$ active slots take $a=\lfloor(p/(C_\ell D))^{1/(\ell-1)}\rfloor$, (m=a+1). If $a\ge1$, then $a\le D$; since the all-site term has $D_I=1$, we have $B(a)\le2^\ell D a^{\ell-1}<p$. If (a=0), use a singleton. Let $\gamma=(\ell-2)/(\ell-1)$. By concavity,
$$
 p^\gamma-(p-m)^\gamma\ge\gamma m p^{-1/(\ell-1)}
 >\gamma(C_\ell D)^{-1/(\ell-1)}.
$$
Thus there are at most $\gamma^{-1}(C_\ell D)^{1/(\ell-1)} k^\gamma$ labels. In particular, no equation exists for integer degrees $k\le\min(D^\ell, c_\ell r^{(\ell-1)/(\ell-2)}/D^{1/(\ell-2)})$ with a sufficiently small positive constant $c_\ell$. The explicit three-site theorem uses (4) directly.

## 5. Sharp cubic minimum degree in the dense-rank balanced regime

Now all three dimensions equal $d$, and $r=\lfloor\varepsilon d^2\rfloor$ with fixed $0<\varepsilon<1/3$. Section 4 shows $\alpha_r=\Omega_\varepsilon(d^3)$ as $d\to\infty$.

The matching upper degree uses the classical coefficient-count argument (the parameter substitution matrix in Kaski–Michałek, ITCS 2025, §5.2), recorded here only to identify the resulting sharp regime. Substitute
$T_{ijk}=\sum_{t=1}^r A_{it}B_{jt}C_{kt}$
in degree-$k$ homogeneous polynomials. The domain has dimension $\binom{d^3+k-1}{k}$. Every image has degree exactly $k$ separately in each of the three banks of (dr) variables, so its dimension is at most $\binom{dr+k-1}{k}^3$. If the domain dimension exceeds the latter bound, there is a nonzero equation vanishing on all rank-at-most-$r$ tensors and hence on their closure.

Take $k=\lceil C d^3\rceil$. For fixed $\varepsilon,C>0$, Stirling's formula gives the limits of the logarithms divided by $d^3$ as (h(1,C)) and $3h(\varepsilon,C)$, where $h(x,C)=(x+C)\log(x+C)-x\log x-C\log C$. As $C\to\infty$, $h(x,C)=x\log C+x(1-\log x)+o(1)$. Their difference tends to $+\infty$, since $1-3\varepsilon>0$. A sufficiently large constant $C=C_\varepsilon$ proves $\alpha_r=O_\varepsilon(d^3)$. In particular this balanced regime is sharp up to dimension-independent constants depending on $\varepsilon$.

## 6. Prior-art gate and precise scope

* [Landsberg–Manivel, *On the ideals of secant varieties of Segre varieties* (2003), especially §§3–4](https://arxiv.org/abs/math/0311388) use polarization and Schur–Weyl theory for specific low-degree ideals. [Sidman–Sullivant, *Prolongations and computational algebra*, Thm 1.2 (2008)](https://arxiv.org/abs/math/0611696) identify a first possible degree component with prolongations. Section 1 uses this classical polarization interpretation; the new bound arises from sections 2–4.
* [Kaski–Michałek, *A Universal Sequence of Tensors for the Asymptotic Rank Conjecture* (ITCS 2025), §§1.4, 5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.64/LIPIcs.ITCS.2025.64.html) explicitly motivate lower bounds on minimum degree beyond ordinary flattenings (including computational examples (d=4,r=6) and (d=7,r=18)), and relate missing degree components to asymptotic rank via their Theorem 8. We do not claim a new asymptotic rank upper bound from that theorem.
* [Doležálek–Michałek, *Nonlinear methods for tensors: determinantal equations for secant varieties beyond cactus* (Feb 2026), §3, §6](https://arxiv.org/html/2602.12762v1) introduce Kronecker–Koszul flattenings and new explicit determinant equations. [Mesawi, *Barriers for Linear and Kronecker–Koszul Flattenings of 3-Tensors* (17 Dec 2026)](https://www.alphaxiv.org/abs/2612.linear-kronecker-koszul-flattenings) bounds certifiable ranks for those methods. Our obstruction instead excludes every polynomial in the low-degree ideal component, independent of how it is produced or evaluated.
* [Ganz, *Five slices, sharp defining degree, and universal affine schemes in tensor border rank* (21 Dec 2026)](https://hexagonmath.org/2612.05634v1) studies the least sufficient degree to define the entire border-rank variety, a different invariant, in $5\times r\times r$. This does not imply a bound on the first nonzero equation. The Dec 24 symmetric-section result concerns vanishing order on lower secants, again not the balanced all-polynomial minimum-degree statement here.
* Classical Young branching and Jucys–Murphy content spectra: [Okounkov–Vershik, *A New Approach to the Representation Theory of the Symmetric Groups. 2*](https://arxiv.org/abs/math/0503040) and [Biane, *Representations of symmetric groups and free probability* (1998), Jucys–Murphy spectral interpretation](https://www.sciencedirect.com/science/article/pii/S0001870898917455). The representation facts themselves are not novel. The grouped-copy application (min of *complementary* dimensions) and adaptive equation exclusion are the proof contributions.
* Direct searches for secant minimum-degree bounds, prolongation/power-ideal nilpotence for arbitrary Segre rank-one directions, and grouped Jucys–Murphy secant arguments, including 2025–26 arXiv/GitHub/Hexagon/alphaXiv, did not identify an equal-scope asymptotic theorem. This is a conservative prior comparison, not a claim that every unpublished result is ruled out.

All proof inequalities concern complex polarization and Hilbert-space positivity, so any characteristic-zero field follows by extending to an algebraic closure and base changing the integer parameter substitution matrix to the complex numbers (rational matrix rank is unchanged under characteristic-zero extension). No fixed positive-characteristic theorem is asserted. In particular, low-degree equation absence is not a computational lower bound on arbitrary circuits or certificates, and no new exact or asymptotic matrix multiplication exponent is asserted.

## 7. Exact reproduction

`verify.py` checks the literal integer permutation actions and the coset expansion with arbitrary extra slots, actual grouped swap expectations, Young branching content bounds, cluster size inequalities and finite dimension comparisons. The fixed suite has 584,732 exact controls (including 1,976 actual grouped swap expectations, 860 different-source-slot regroupings, 184 literal coset vector identities, and 67,864 Young branching box checks). Independent hostile reviews of the full mathematical proof passed, and the complete verifier reproduced byte-identically on independent runs. All arithmetic in the checks is exact; the checks are regression fixtures, not a replacement for the proof. Run `bash replay.sh` for byte-identical JSON.
