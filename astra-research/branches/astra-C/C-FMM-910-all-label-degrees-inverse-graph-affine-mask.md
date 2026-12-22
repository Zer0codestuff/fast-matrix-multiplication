# C910 · Every label degree: replace norm-one by an inverse graph over the original field

**Candidate requiring independent audit.** For every fixed $0<\alpha<1/10240$, all sufficiently large $m$, and width $1\le w\le Q^\alpha$ with **$Q=2^m$ (odd m included)**, the masked product on the $Q^3$ incidences $y=ax+b$ has an exact signed-ternary circuit over every associative unital data ring using $Q^3+O_\alpha(Q^{3-\eta})$ ordered products for some $\eta>0$. This is a count of bilinear products, not total arithmetic. The coordinate-preserving rectangular black-box barrier C908 applies. §5 also gives a conservative positive width exponent for **each fixed odd characteristic of the label field**, again all sufficiently large exponents m. The data ring never needs the label field.

C909 used a quadratic-extension label field and norm-one rotations. The new selector uses neither; instead it projects the quotient type to evaluations, and moves each diagonal pair by $(sv,s^{-1}v)$, where $s$ and $s^{-1}$ solve the same affine constraints in the field itself. This changes the partition, not just the norm-one fibre estimate.

## 1. General inverse-fibre lemma

Let $K$ be a field of $Q=p^m$ elements and $U$ a nonempty affine Fp-subspace of codimension $c$. The number of $s\in K^\times$ for which $s,s^{-1}\in U$ is at least
$$
      (Q-1)p^{-2c}-2\sqrt Q.
$$
Indeed expand each indicator by the additive characters of its direction space's annihilator. The double-trivial term contributes $(Q-1)p^{-2c}$. A term with just one nontrivial character gives a sum of modulus 1 over the nonzero field elements, since inversion permutes them. If both are nontrivial, their product gives an ordinary Kloosterman sum of modulus at most $2\sqrt Q$ by Weil (in even characteristic see [Conrad](https://www.sciencedirect.com/science/article/pii/S0022314X02000112)). The coefficients have modulus $p^{-2c}$ and there are at most $p^{2c}-1$ nontrivial terms. This proves the claimed lower bound, including in even characteristic. In particular it is positive for $c\le m/4-\Delta$ if $\Delta$ has a sufficiently large absolute lower bound (and in these instances $\Delta\to\infty$). The membership and inversion tests are finite; this is not a fast direction-generation claim.

## 2. Binary parameters and literal Riemann–Roch selector

Use C909 §1's García–Stichtenoth tower over F2, including its proof of the degree-four places, full constants, genus jump at most 5, and existence of a place E of degree exactly m. Select $g$ with $m/160<g\le m/32$ and let $K=\kappa(E)\cong\mathbb F_Q$, now the label field itself. Take $n=\lfloor g/2\rfloor$ degree-four places $P_i$, put $G=\sum_iP_i$, and take the same divisors $bP_\infty$ and $(m-1-b)P_\infty$ with $b=4n+2g-1$. Denote them B and A respectively, as divisors. Evaluation at E injects $\mathcal L(A+B)$, and evaluation at the $P_i$ surjects from each of $\mathcal L(A),\mathcal L(B),\mathcal L(A+B)$ by the dimension drop of $\deg G=4n$. Identify $\mathcal L(H)$ for these divisors with their injections into K.

Let $\pi:K\to M:=\prod_i\kappa(P_i)$ be an F2-linear extension of the simultaneous evaluation from $\mathcal L(A+B)$. It is surjective already on $\mathcal L(A)$. Take a binary code $C\subseteq\mathbb F_2^n$ of even dimension $d=2\lfloor g/64\rfloor$ and minimum weight $s_0=\lceil n/3\rceil$. It exists by the greedy linear Gilbert calculation: $d/n\to1/16<1-H_2(1/3)$. Fix a single linear section from its coordinate values (in the prime subfields of $\kappa(P_i)$) into $\mathcal L(B)$; its image $V$ is a subspace of K of cardinality $k=2^d$. For every $v\in V$, evaluations $\pi_i(v)$ are the literal corresponding 0/1 symbols. Set
$$
    S=\{t\in M:\text{at least }s_0\text{ blocks of }t\text{ are zero}\}.
$$
The section, target type space M and bank type set S are independent of the directions chosen below. By uniformity of each independent direct-product block,
$$
  |S|/|M|\le\binom n{s_0}2^{-4s_0}
       \le 2^{-\theta n+O(1)},\qquad \theta=4/3-H_2(1/3)>0.4 .
$$
Here moving the rounded $s_0/n$ to $1/3$ changes the entropy exponent by $O(1)$.

For each type $t\in M$, choose $s\in K^\times$ with both $s$ and $s^{-1}$ in
$$
     U_t=\{a\in\mathcal L(A):\pi(a)=-t\}.
$$
The affine set is nonempty even for arbitrary t. Its codimension over F2 in K is $c=b+g+4n=8n+3g-1\le7g-1$, because $\dim\mathcal L(A)=m-b-g$. Thus $m/4-c\ge g+1$, and §1 gives the required s. For every $v\in V$, both $sv$ and $s^{-1}v$ are evaluations of actual products from $\mathcal L(A)\mathcal L(B)\subseteq\mathcal L(A+B)$. Therefore
$$
    \pi_i(sv)=\pi_i(s^{-1}v)=-t_i\pi_i(v) .
$$
This uses no fictitious multiplicativity of the extended map outside the RR product space.

## 3. Partition of quotient fibres, crossings, and the lift

The quotient of a desired line-point incidence is the pair of its slope and abscissa $(a,x)$. Put $T(a,x)=\pi(x)-\pi(a)\in M$. Given t, the F2-subspace
$$
    H_t=\{(sv,s^{-1}v):v\in V\}\subseteq K^2
$$
has size k and is contained in $\ker T$ by the equality of evaluations. Thus the whole affine fibre $T=t$ partitions into cosets of $H_t$, a legitimate full partition even though t has only the projected information and the direction changes between fibres. For a chosen coset representative $(a_0,x_0)$ let $a_i=a_0+s v_i,\ x_i=x_0+s^{-1}v_i$, where the $v_i$ enumerate V. For every $\beta\in K$ let
$$
      b_i=\beta-s x_0 v_i,\qquad y_i=a_i x_i+b_i.
$$
Exactly as in C909, these matchings contain distinct physical lines and points; for each quotient pair the variable $\beta$ gives every intercept once. All wanted outputs partition into $Q^3/k$ matchings.

In a crossing $i\ne j$ let $\lambda=v_j-v_i\ne0$. Then its type is $T(a_i,x_j)=t+\pi(s^{-1}\lambda)$ and this vanishes at all support positions of the codeword for $\lambda$. Its physical offset is
$$
       y_j-a_i x_j-b_i
         =(a_j-a_i)x_j+(b_j-b_i)=\lambda v_j
         \in D:=\{(v-u)v:u,v\in V,\ u\ne v\}.
$$
Thus the fixed pool needs only type in S and offset in D, with $|D|\le k^2$. Offset zero is allowed as explained in C909, since a cross-pair in one matching can be a target pair in a different matching but not a diagonal of its own matching. To count the pool exactly for a specified type $t'$ and offset $d'$: choose all $Q^2$ possibilities for $(a,b)$; there are $Q/|M|$ values of x from $\pi(x)=t'+\pi(a)$; then y is forced by the offset. Hence there are **$Q^3/|M|$** physical pairs for each type/offset, not $Q^2$ as under C909's full quotient type.

## 4. Width and error price

Use C892 §1 unchanged, of width $2\le w\le2^{d/2}+1$, and bank the $w^2$ ordered lane monomials per physical crossing coordinate. The price is
$$
  Q^3\left(1+\frac{w-1}{2^{d/2}}+w^2 k^2\frac{|S|}{|M|}\right).
$$
For $\alpha<1/10240$, $2^{d/2}\ge 2^{g/64-1}> Q^{1/10240}/2$ implies the private excess is a negative power uniformly for the claimed widths. In particular $w^2\le k$ eventually. The bank excess fraction is at most $2^{3d-\theta n+O(1)}$, which is a negative power: $3d\le3g/32$, $\theta>0.4$ and $n\ge g/2-1$. Width one requires exactly $Q^3$ products. The inputs, output correction, and ring order remain signed and unchanged; only the choice of physical pairs has changed.

## 5. Odd label characteristics, conservative constants

Fix an odd prime p. Use the same second tower with equation
$x_{i+1}^p+x_{i+1}=x_i^p/(x_i^{p-1}+1)$ over Fp. The simple-pole argument of C909 yields a rational pole, full constants, and the scalar extension to Fp² has genus $(p^{\lfloor j/2\rfloor}-1)(p^{\lceil j/2\rceil}-1)\le p^j$. The genus jump is at most $p+1$ for $j\ge2$. The set of $x_1\in\mathbb F_{p^2}$ with nonzero trace and outside Fp has $(p-1)^2$ elements: there are $p(p-1)$ nonzero-trace elements, of which $p-1$ lie in Fp. They split at every extension, by the formula $x^{p+1}/(x^p+x)\in\mathbb F_p^\times$. The next variable has nonzero trace too, whether or not that next value lies in Fp; already the degree-two first coordinate guarantees a degree-two orbit. These give at least $(p-1)^2p^{j-1}/2\ge(p-1)g/3$ degree-two places on the descended tower.

Take $C_p=6p+8$, choose $m/[C_p(p+1)]<g\le m/C_p$, and let $n=\lfloor g/3\rfloor$. For each of n code coordinates i take **one degree-two place $P_{i,\eta}$ for every $\eta\in\mathbb F_p^\times$**, all distinct. Their total degree $D_G=2(p-1)n\le2(p-1)g/3$. Let $B=(D_G+2g-1)P_\infty$, $A=(m-1-\deg B)P_\infty$. Evaluation at E of degree m is injective on their sum degree $m-1$, while each is surjective on this complete evaluation quotient by Riemann–Roch (subtract all the chosen places and the degrees remain at least $2g-1$). The degree-m place exists by the same Hasse–Weil proper-divisor argument for fixed p. Copy each code coordinate into the prime subfield at every one of its $(p-1)$ places, via one section for $\mathcal L(B)$. Take a p-ary code of even dimension $d=2\lfloor n/200\rfloor$ and distance $\lceil n/2\rceil$. This exists by greedy avoidance since the radius $\lceil n/2\rceil-1$ p-ary Hamming-ball size is at most $2^n(p-1)^{n/2}\le p^{24n/25}$. For the last inequality, $2\sqrt{p-1}\le p^{24/25}$ first holds at p=3 ($2^{75}<3^{48}$) and the function $\frac{24}{25}\log p-\frac12\log(p-1)$ is increasing for $p\ge3$.

Set t equal to the full evaluation-quotient type $\pi(x)-\pi(a)$ again. At each place $(i,\eta)$, impose $\pi_{i,\eta}(s)=\pi_{i,\eta}(s^{-1})=-t_{i,\eta}/\eta$ within $\mathcal L(A)$. The codimension of that common affine fibre is $2D_G+3g-1 < m/4-\Omega(g)$ because $2D_G+3g\le(4(p-1)/3+3)g<(6p+8)g/4$. Thus §1 applies. Let S comprise types for which some block at one of the $(p-1)$ places vanishes in at least $\lceil n/2\rceil$ distinct code coordinates. Its fraction within the evaluation quotient is at most
$$
  \binom n{\lceil n/2\rceil}
     \left(\frac{p-1}{p^2}\right)^{\lceil n/2\rceil}
       \le\left(\frac{2\sqrt{p-1}}p\right)^n\le p^{-n/25}.
$$
For a crossing $\lambda$, it vanishes in each nonzero code position i at the place marked by that code symbol. The partition and the offset are unchanged, now over Fp; all local lane labels have size $p^{d/2}$. The bank excess is bounded by $p^{3d-n/25}\le p^{-n/100}$ for $w\le p^{d/2}$. Thus the same theorem holds over **every fixed odd prime label characteristic p** for all large m and every $0<\alpha<1/[600(6p+8)(p+1)]$, since $d/2\ge g/600-O(1)$. The signed circuit over data rings still only uses integers $0,\pm1$. This bound is not claimed uniform as p itself grows.

## Verification scope

C909's finite replay proves the exact affine-intercept identities and width-three signed tape but does not check the projected quotient or the inverse graph. Those changed parts have separate finite replay. Rigor rests on the inverse-graph character estimate, the identified RR product and evaluation spaces, and the quotient partition above, not on finding a finite fixture with a smaller price.

Run `PYTHONDONTWRITEBYTECODE=1 python3 fmm_C910_inverse_projected_type_replay.py`.
This recomputes each finite inverse-graph Fourier coefficient by
integer Walsh transform, including all 1,023 nontrivial coefficients
of a genuine genus-zero product-evaluation patch at Q=65536 where
each one of the 16 type fibres contains at least 54 inverse directions.
Here A has degree 14, B has degree 1, the evaluation place has degree
16, and the zero-block test is at a separate degree-four place.
It also exhausts all physical incidences, projected-price fibres and
oriented crossings at Q16,Q32,Q64 and replays all 36,864 ordered
width-two ring outputs over M2(Z) at Q16 and Q32. Q32 expressly has
odd label exponent. This check is not a finite count asymptotic
certificate.
