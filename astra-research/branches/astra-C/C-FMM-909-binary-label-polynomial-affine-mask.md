# C909 · Polynomial width at the incidence output bound, with binary label fields

**Candidate, novel scope not assumed.** For every fixed $0<\alpha<1/10240$, for all sufficiently large integers $m$, let $Q=2^{2m}$ and let $1\le w\le Q^\alpha$ be an integer. Given independent row vectors $A_{a,b}$ and column vectors $B_{x,y}$ of width $w$ for all $a,b,x,y\in\mathbb F_Q$, compute all ordered products
$$
  D_{(a,b),(x,y)}=\sum_{\ell=1}^{w} A_{a,b,\ell}B_{x,y,\ell}
       \qquad\text{only where } y=ax+b .
$$
There are $Q^3$ such outputs. Over every associative unital data ring (unrelated to the binary label fields) the same signed-ternary circuit uses $Q^3+O_\alpha(Q^{3-\eta})$ data products for some $\eta>0$. There is no claim of $O(Q^3)$ total operations, any improvement to dense matrix multiplication, or coverage of label fields of odd extension degree over F2. Over fields the output flattening lower bound is $Q^3$. C908 explains why this does not follow by composing coordinate-preserving dense rectangular calls, even allowing computation outside the mask.

This proof combines the norm-one fibre / algebraic-geometry approach of B with a new characteristic-independent **affine intercept lift**, binary place descent, the C892 private tape and compatible constants. None of the finite fixtures below substitute for the asymptotic construction.

## 1. Tower over F2 with many degree-four places

Use the [García–Stichtenoth second tower](https://doi.org/10.1006/jnth.1996.0147) written over F2, $F_j=\mathbb F_2(x_1,\ldots,x_j)$ with
$$
  x_{i+1}^4+x_{i+1}=\frac{x_i^4}{x_i^3+1}.
$$
It has full constants F2: inductively the place at infinity chosen above the pole of $x_1$ is rational, and $x_i$ has pole order one there. Indeed the right hand side has pole order one on level i; in an extension its order is e, which must be four times the pole order of $x_{i+1}$ on the next level. Since the polynomial degree is four, $e=4$, residue degree is one, and that pole order is one. This also establishes the extension degree at each step. The scalar extension to F16 is the usual tower with genus
$$
    g_j=(4^{\lfloor j/2\rfloor}-1)(4^{\lceil j/2\rceil}-1).
$$
Genus is unchanged by constant field extension. For $j\ge2$ the next genus is at most $5g_j$, because the ratio is $4+3/(4^t-1)\le5$ for the corresponding $t\ge1$. Also $g_j\le4^j$.

All twelve values $x_1\in\mathbb F_{16}\setminus\mathbb F_4$ split at every extension on the F16 base: for such $x$, rewrite the right hand side as $x^5/(x^4+x)\in\mathbb F_4^*$. The trace $z\mapsto z^4+z$ onto F4 has four preimages of this nonzero value, all still outside F4, and the derivative is one. Thus there are $12\,4^{j-1}$ distinct F16 rational places with such $x_1$-values. Every one has orbit length four under the constant Frobenius over F2 since already its $x_1$-value does. They give $3\,4^{j-1}\ge3g_j/4$ distinct degree-four places over F2. This removes any requirement that the exponent m of the relative field be divisible by 4.

For each large m choose the largest level $j$ with $32g_j\le m$. Then $m/160<g=g_j\le m/32$. There is a place E of degree exactly m on this function field. Indeed, writing $N_h$ for the number of rational places after constant extension to F2^h and $B_h$ for the number of degree-h places on the F2 curve, $N_h=\sum_{e\mid h}eB_e$. Hasse–Weil gives $N_m\ge 2^m+1-2g2^{m/2}$; crude overbilling of proper divisors by all $h\le m/2$, bounding $h B_h\le N_h$ via the opposite Hasse–Weil inequality, subtracts at most $O(m(g+1)2^{m/2})$. Thus $mB_m>0$ for all sufficiently large m. Let $K=\mathbb F_{2^m}$ be the residue field at E, and $L=\mathbb F_Q$ its quadratic extension.

## 2. Bilinear local evaluation and a small set of types

Choose $n=\lfloor g/2\rfloor$ distinct degree-four places $P_1,\ldots,P_n$ as above, and $P_\infty$ the rational pole. Write $G=\sum_i P_i$, $b=4n+2g-1$, $B=bP_\infty$ and $A=(m-1-b)P_\infty$. Ignore the collision of letter $B$ for this divisor versus the input array; here only divisors are used. Evaluation at E injects $\mathcal L(A+B)$ into K because $\deg(A+B-E)=-1$. For each $H=A,B,A+B$, evaluation of $\mathcal L(H)$ onto $\prod_i\kappa(P_i)$ is surjective: $\deg(H-G)\ge2g-1$ (for B equality, for A $m-8n-2g\ge2g-1$); Riemann–Roch gives an exact dimension drop (4n). In particular all these evaluations are simultaneous, not independent choices of lifts at different places.

Choose a binary linear code $C\subseteq\mathbb F_2^n$ of even dimension $d=2\lfloor g/32\rfloor$ and minimum weight at least $s_0=\lceil n/4\rceil$. A greedy binary linear Gilbert bound suffices: for current dimension $d'<d$ the count of words forbidden when adding a generator is at most $2^{d'}\sum_{i<s_0}\binom ni\le2^{d'+nH_2(1/4)}<2^n$ for large g, since $d/n\to1/8<1-H_2(1/4)$. Lift all codewords by **one F2-linear section** of the evaluation from $\mathcal L(B)$ under which the symbols 0,1 are the same in each $\kappa(P_i)\cong\mathbb F_{16}$. At E these lifted functions form an F2-subspace $V\subseteq K$ of size $k=2^d$, by injectivity at E and linear independence of the lift. The evaluation of each lifted $\lambda\in V$ at the $P_i$ equals its codeword.

Use any K-basis $1,\omega$ of $L/K$, not necessarily from the constants of the curve. For every $P_i$, extend the F2-linear evaluation $\operatorname{ev}_E \mathcal L(A+B)\to\kappa(P_i)$ to all K, and act coordinatewise in the chosen basis on L. Denote the resulting map by $\pi_i:L\to\kappa(P_i)^2$; the simultaneous map $(\pi_i)_i$ is still surjective. Let $S\subseteq L$ be those types $t$ with at least $s_0$ zero blocks $\pi_i(t)$. Uniform t has independent uniform blocks because the simultaneous map is a surjection of finite vector spaces, so
$$
   |S|/Q\le\binom n{s_0}2^{-8s_0}\le 2^{-n}.
$$

For each $t\in L$, constrain $z=z_0+\omega z_1$ with $z_0,z_1\in\operatorname{ev}_E\mathcal L(A)$ by all equations $\pi_i(z)=\pi_i(t)$. These are consistent by the evaluation surjection for A. The resulting affine F2-space has codimension
$$
  c = 2(b+g)+8n=16n+6g-2 \le 14g-2 ,
$$
using $\dim\mathcal L(A)=m-b-g$. It contains a norm-one z. To verify this claim: define a nontrivial additive character $\psi$ on K, and all additive characters of L by $z\mapsto\psi(\mathrm{Tr}_{L/K}(a z))$. For $a\ne0$, the Fourier coefficient of the norm-one circle is $-\sum_{x\in K^*}\psi(x+N(a)/x)\$, a Kloosterman sum up to sign. Indeed $v=az$ has norm $N(a)\ne0$, and the number of v of trace (t') plus the number of x with $x+N(a)/x=t'$ is 2. When $t'\ne0$ the associated quadratic is either split distinct or irreducible; when $t'=0$ it has precisely one double root in the perfect field K, counted once each. Character summation proves the negative sign. By the [Kloosterman bound in even characteristic](https://www.sciencedirect.com/science/article/pii/S0022314X02000112) the nontrivial coefficients have modulus at most $2\sqrt{|K|}$. Affine orthogonality therefore bounds the number of norm-one points in the fibre below by
$$
   (|K|+1)2^{-c}-2\sqrt{|K|}>0
$$
for large g: $m/2-c\ge2g+2\$. No uniform generation-time bound is needed here; one can find the direction by finite search.

For this chosen z and any nonzero $\lambda\in V$, whenever the corresponding code symbol at i is 1, use $\mathcal L(A)\mathcal L(B)\subseteq \mathcal L(A+B)$ and the literal componentwise multiplication by the K-scalar $\lambda$. These give $\pi_i(z\lambda)=\pi_i(z)$ at that position, regardless of the arbitrary outside extension of $\pi_i$; only the original RR evaluation applies to $z\lambda$. Consequently $\pi_i(t+z\lambda)=0$ in at least $s_0$ blocks. For every t we have $t+z(V\setminus\{0\})\subseteq S$.

## 3. Affine interception without dividing by two

Put $f(a)=-\bar a$, where bar is the conjugation of $L/K$. The quotient type for a slope and an abscissa is $t=x-f(a)$. For each t pick a direction s with $f(s)=z$ from §2; $N(s)=1$. Partition all slopes into cosets of $sV$; fix a representative $a_0$ and $x_0=f(a_0)+t$. Parameterize the coset by $a_i=a_0+s v_i, x_i=x_0+f(s)v_i$, $v_i\in V$. For every $\beta\in L$ use the matching
$$
    b_i=\beta-s x_0 v_i,\qquad
    y_i=a_i x_i+b_i.
$$
There is no /2 or other denominator. Each is a matching of distinct lines and points; x and a each vary injectively with $v_i$. As $\beta$ varies the diagonal intercept on a fixed quotient pair runs through L bijectively. Different t or cosets have disjoint quotient diagonals. Thus all $Q^3$ incidence outputs appear once, in $Q^3/k$ matchings.

For the cross-pair $(L_i,Q_j)$ with $i\ne j$, direct expansion gives type in S and offset in the small, fixed pool
$$
    y_j-a_i x_j-b_i
     =(a_j-a_i)x_j+(b_j-b_i)
     =s f(s)(v_j-v_i)v_j
     =-(v_j-v_i)v_j \in D:=-\{(v-u)v:u,v\in V, u\ne v\}.
$$
Here $s f(s)=-N(s)=-1$ in every characteristic. Unlike the symmetric odd-characteristic intercept, $D$ may contain zero and $|D|\le k^2$. Zero is harmless: a bank key depends just on the two physical coordinates and the two lanes, and that key is used to correct only cross monomials in the current matching. The same physical pair may be a target somewhere else without identifying the two outputs or creating a same-matching diagonal error. Counting all physical pairs of a given type and offset still gives exactly $Q^2$ (choose line parameters (a,b), then solve for (x,y)). No graph is assumed to avoid overlap of the bank with the mask.

## 4. Signed ordered products and uniform parameters

By C892 §1, for a matching of size $k=(2^{d/2})^2$ and width $2\le w\le 2^{d/2}+1$, there are $k+(w-1)2^{d/2}$ private products with signs in $\{-1,0,1\}$. The bank uses at most $w^2$ literal lane monomials per physical cross-pair and is computed only once. The tape proof cancels other diagonals within the matching symbolically, so does not require the global bank to be disjoint from the mask. Thus
$$
  R\le Q^3\left(1+\frac{w-1}{2^{d/2}} + w^2 k^2\frac{|S|}{Q}\right)
     \le Q^3\bigl(1+O(Q^{\alpha-1/10240})+2^{3d-n}\bigr).
$$
Here $d/2\ge g/32-1>m/5120-1\$, $Q=2^{2m}$, and strict alpha ensures $w\le 2^{d/2}$ eventually. The remaining exponent $3d-n\le -5g/16+1\$ since $d\le g/16$ and $n\ge g/2-1$. Therefore the error is a uniform negative power of Q. Width one uses precisely $Q^3$ ordinary products. The matching construction uses field/tower operations only to generate label indices; all ring values are handled by the signed C892 tape and literal ordered corrections.

## Verification and comparison boundary

For an independent finite replay, run
`PYTHONDONTWRITEBYTECODE=1 python3 fmm_C909_even_label_geometry_replay.py`.
Checks: direct trace/norm multiplicities and additive sums for relative fields F4,F8,F16; all Q³ physical diagonals and all oriented crossing offsets for Q16 and Q64, sampled physical diagonals of Q256; the Q16 exact width-three tape on 4096 M2$Z$ outputs, including 3072 oriented on-mask crossing uses and 4082 noncommuting private gates. The fixture uses arbitrary direction choice with the corresponding S, not the large-stage RR selector and not an empirical speedup. Structural splitting counts and parameter inequalities have separate audit log where available. Prior comparison is to the specific masked operator and the leading Q³ bilinear product price, not to the unrelated dense width threshold, total arithmetic, or the global exponent. No priority claim absent independent source comparison.
