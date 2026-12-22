# Border rank of alternating matrix–vector multiplication over every field

For \(n\ge2\), let \(T_n\) be the exterior product \(V\times V\to\bigwedge^2V\) on an \(n\)-dimensional space. Equivalently, permuting the tensor's modes gives alternating matrix–vector multiplication with one coefficient per off-diagonal pair. Write \(e=\binom n2\).

| Field | Native Laurent border rank | Geometric border rank |
| :--- | ---: | ---: |
| Characteristic different from two | \(\lceil n^2/2\rceil\) | \(\lceil n^2/2\rceil\) |
| Characteristic two | \(e+1\) | \(e+1\) |

The real Euclidean border rank is also \(\lceil n^2/2\rceil\). The odd-characteristic upper bound uses a single explicit integer polynomial tape at first coefficient order three. The characteristic-two upper bound uses order two, which is minimal at width \(e+1\) for \(n\ge3\), even over an algebraic closure.

Approximation order here means the first nonzero \(t\)-coefficient of the sum of products with regular factors, not the degree of the normalized error. These are border-rank statements for a structured bilinear problem. The [exact rank \(e+n-1\)](https://hexagonmath.org/pdf/2611.01113v1) is prior work and is unchanged. No unrestricted square multiplication rank, exponent, or arithmetic runtime improvement is claimed.

## 1. Integer degeneration in even size

Write n=2s and use physical basis a_1,...,a_s,b_1,...,b_s. Define [u,v]=u⊗v−v⊗u, u⊙v=u⊗v+v⊗u and u²=u⊗u; the two tensor factors are independent inputs. Use the dyad

    P(p,u,h)=(p+t u+t²h)⊗(p−t u+t²h)
            =p²+t[u,p]+t²(p⊙h−u²)+t³[u,h]+t⁴h².

For each i retain the following dyads, counting each one only once:

    M_i0 = P(a_i,0,0),
    M_ij = P(a_i,b_j,h_ij)    all j, h_ij=b_j if i<j, otherwise 0.

For each i<j let w=b_i+b_j. Add the two dyads

    S_i|j = P(a_i,w+a_j,w+b_j),
    S_j|i = P(a_j,w−a_i,−w).

The count is s(s+1)+2 binom(s,2)=2s². Write D_ij=M_ij−M_i0. Its first-order coefficient is [b_j,a_i]. For each i<j define a pair of finite differences

    Q_i|j=M_i0−M_ii−M_ij+S_i|j,
    Q_j|i=M_j0−M_ji−M_jj+S_j|i.

Both have zero constant coefficient and the same first-order coefficient [a_j,a_i]. Their second-order difference is a_i²−a_j²: the two quadratic coefficients are respectively

    a_i⊙w−b_i⊙b_j−w⊙a_j−a_j²,
    −a_j⊙w−b_i⊙b_j+w⊙a_i−a_i².

The cubic coefficient of Q_i|j−Q_j|i is

    [b_i,b_j]+[a_j,b_i]+2[a_j,b_j]−[a_i,b_i]−[a_i,b_j].

Indeed ordinary M dyads have zero cubic coefficients since h_ij is parallel to b_j; the two special cubic coefficients are [w+a_j,w+b_j] and [w−a_i,−w]. Consequently

    R_ij = Q_i|j−Q_j|i−t²(M_i0−M_j0)
               +t²(D_ji+2D_jj−D_ii−D_ij)
           = t³[b_i,b_j] mod t⁴.

Use −t²D_ij for the ordered wedge [a_i,b_j], −t²Q_i|j for [a_i,a_j], and R_ij for [b_i,b_j]. For each of the retained dyads, collect its coefficients in all output formulas into a single polynomial output vector. This is exactly one rank-one trilinear summand per retained dyad. The resulting polynomial tensor equals t³T_n modulo t⁴. In particular there are no hidden repeated multiplications from the reuse of D or Q. The entire identity takes place over Z[t] and remains valid after any specialization of the coefficient ring.

## 2. Odd sizes and optimality

If n=2s+1, append a basis vector p to the even construction. Add p² and P(p,x,0) for each of the 2s old basis vectors x. Then t²(P(p,x,0)−p²)=t³[x,p] modulo t⁴. This is 2s+1 new dyads, bringing the count to 2s²+2s+1=ceil(n²/2).

For the lower bound in characteristic not two use the standard first Koszul flattening on one of the n-dimensional physical factors. On basis indexed by an edge i<j and an added index k it sends

    (ij,k) ↦ (e_i∧e_k)⊗e_j−(e_j∧e_k)⊗e_i.

It has n*e rows and columns. Permute both by the multiset of three physical indices. With two equal indices its blocks are units. With three distinct indices the 3×3 block has determinant of absolute value 2. Thus it has full rank n*e in every odd characteristic, including characteristic zero. Each rank-one tensor has Koszul flattening rank at most n−1. Minors give the same upper rank for limits, hence geometric border rank at least ceil(n*e/(n−1))=ceil(n²/2). The explicit upper proves all the equalities stated. In particular evaluation at nonzero real t followed by dividing the result by t³ gives a sequence of real rank-at-most-ceil(n²/2) tensors converging to T_n. The lower applies to integer Laurent tapes as well by passing to Q.

## 3. Literal native width-e+1 order-two formula

Use a basis e_0,...,e_(n-1) of physical linear forms, and write [a]^2=a⊗a for a dyad on the two physical arguments, not for a polynomial square. Characteristic two means e_i∧e_j is represented by e_i⊗e_j+e_j⊗e_i. Use one copy of each dyad

    P_0 = [e_0]^2,
    P_i = [e_0+t e_i]^2                         (i>0),
    P_ij = [e_0+t(e_i+e_j)]^2                   (0<i<j<n).

There are 1+(n-1)+binom(n-1,2)=e+1. As literal dyad identities,

    t(P_i+P_0) = t²(e_0∧e_i)+t³[e_i]^2,
    P_ij+P_i+P_j+P_0 = t²(e_i∧e_j).

Multiplying these by the independent slice coefficients for the corresponding edges, and collecting the common P's, gives one simple trilinear term per P. Its sum is t² times the target plus a t³ tail. All coefficients are defined over F2 and no denominator is needed for writing the polynomial tape.

## 4. Lower border width in every characteristic

The alternating-slice flattening has rank e. If geometric border width e were possible, take a specialization of tensors of rank at most e to the target, over an algebraically closed extension and a curve or valuation ring. Generically the slice flattening must have rank e (some nonzero target minor remains nonzero), so its image is the e-dimensional span of the rank-one dyads of the decomposition. These image spaces specialize to the target's image by that same full-rank minor chart. At least one of the projective rank-one dyads specializes, by projectivity of the Segre, possibly after passing to an extension or a dominating valuation ring supporting a decomposition. Its limit is nonzero projectively and lies in the limiting image, by closedness of incidence in the Grassmannian. But the limiting image is the alternating matrix space, where every nonzero matrix has rank at least two in every characteristic. This rules out width e. Together with §3 it gives equality in characteristic two.

## 5. No first-order tape at width e+1 for n≥3, even over an extension

Suppose a sum of r=e+1 simple tensors of power series factors is tT+O(t²). Normalize both physical factors of each term to be primitive by moving any common t-power into its slice factor; a zero term may be padded using arbitrary primitive physical factors. Let A0 be the span of the leading slice vectors (in the e-dimensional slice factor), put k=e-dim A0, and let D be the span of the leading physical dyads. The constant identity, viewed as the product of the slice-column matrix and the dyad-row matrix, gives dim D≤r-dim A0=k+1. Quotienting the first derivative identity by A0 kills both physical derivatives. It shows D contains a k-dimensional slice space of alternating matrices: the quotient of the target on its first leg still has rank k for that flattening.

The quadratic diagonal map on D, M->M(x,x) as a polynomial, consequently has image dimension at most one. It is not zero since each leading dyad is nonzero and the polynomial product of its two factors is nonzero. Its image is therefore a line spanned by one split quadratic b c, and unique factorization implies every leading physical dyad is proportional to b⊗c or c⊗b. This works over the actual field, with arbitrary rank-one signs, and also if b and c are proportional.

The first derivative in each term has a leading physical factor in span(b,c) on at least one of its two physical sides. Hence the derivative restricted to their common physical annihilator on both sides is zero. For n≥4 this annihilator has dimension at least two, incompatible with the alternating target. The same rules out proportional b,c for n=3.

For independent b,c in n=3 extend to a basis b,c,d. Group the terms by the leading dyad rays b⊗c and c⊗b. The matrices in the b⊗c group can contribute to the d⊗c and b⊗d entries at first order, whereas the c⊗b group can contribute to neither of those; all contributions there are multiples of leading slice factors. Since the required slice coefficient vectors in these two positions are independent, the first group needs at least two independent leading slice vectors. The same is true for the other group using d⊗b and c⊗d. Within each group the constant vanishing gives a dependence with all coefficients nonzero on the leading slice vectors (absorb the nonzero dyad weights). Thus each group needs at least three terms, contradicting r=4. This covers absent groups too. n=2 already has exact rank two, so no claimed minimum-order penalty there.

The impossibility is for native constant-coefficient fields with any polynomial or formal power-series curves, including algebraic closures. A negative-power tape giving T+O(t) is counted at order d if multiplication of each product by a common global t^d yields power series factors and sum t^d T+O(t^(d+1)); in particular the statement excludes the usual order-one factorizations with regular factors and this normalization. It does not exclude wider order-one tapes.

## 6. Prior work and exact replay

[Fawzi et al., AlphaTensor, Figure 4](https://www.nature.com/articles/s41586-022-05172-4) gives the general exact upper construction; [Liu, November 2026, Theorem 6.1](https://hexagonmath.org/pdf/2611.01113v1) proves the matching exact rank in every characteristic. [Ye–Lim, §15](https://www.stat.uchicago.edu/~lekheng/work/struct.pdf#page=40) discuss alternating matrix–vector multiplication, and [Krishna–Makam](https://arxiv.org/abs/1801.00496) give the size-three determinant results. The [shared cross-product result](../shared-cross-product-real-border/) concerns a different batched problem with physical size three. The new constructive contribution is the all-size integral degeneration attaining the Koszul lower bound in odd characteristic, and the sharp width and first order in characteristic two. ArXiv, GitHub and 2025–26 preprint searches did not locate these all-size native formulas.

Replay with Python 3 and the standard library:

    set -o pipefail
    shasum -a 256 -c SHA256SUMS
    python3 -B verify_odd.py | cmp - verified-odd.txt
    python3 -B verify_char2.py | cmp - verified-char2.txt

The odd replay checks the literal ordered coefficients of the complete degree-zero-to-three window and the signed Koszul blocks. The characteristic-two replay checks the complete order-two tape, finite binary slice ranks and the two entry pairs used in the three-dimensional order-one obstruction. Neither proof depends on extrapolation from these finite checks.
