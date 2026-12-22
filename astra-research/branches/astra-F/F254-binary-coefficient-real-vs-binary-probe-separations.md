# F254 — Same 0/1 MM-probe tensor, real/binary rank gap nearly a factor of two

**Concrete 0/1 family.** There is an explicit set of d=30 binary coefficient matrices defining d linear probes of an ordinary d×m by m×d product for each m. Their single integer tensor has exact rank dm over R and C; over F2 its rank is at least
    
    ceil(dm · (2−1/(3·2^29−1))).

Thus the same 0/1 probe task has a binary-to-real rank ratio at least (2-6.21·10^{-10}), uniformly in m. The very same 0/1 construction with d=330 or d=7,590 gives gaps even closer to 2. This does not claim that 2 is an upper bound for the ratio, that the sets of allowed d are unbounded under these particular path constructions, or that the probe task is the full product. F252 gives a uniform all-degrees separation with unrestricted integer coefficients.

## 1. Binary coefficient basis from a folded path

For d_i define (T_{d_i}) to be the adjacency matrix of the length-d_i path with one endpoint loop of weight 1. Let (P_0=1,P_1=x,P_{k+1}=xP_k-P_{k-1}), which makes each P_k monic of degree k. Then
    
    (P_0(T_{d_i}), P_1(T_{d_i}),ldots,P_{d_i-1}(T_{d_i}))

have only entries 0 and 1 over the integers. Here is a coefficient proof without a floating spectral estimate.

On the ordinary loop-free path of size n, write (v_i=e_i-e_{-i}) in the cyclic shift module of period (2(n+1)), for 1≤i≤n. With the usual conventions (v_0=v_{n+1}=0), (v_{-i}=-v_i), the sum of right and left shifts acts on these v_i as the ordinary path adjacency (A_n). The identity (P_k(z+z^{-1})=sum_{j=0}^k z^{k-2j}) follows from the recurrence. So (P_k(A_n)v_i) is the corresponding sum of (v_j) on the arithmetic progression from i−k to i+k, step 2. For k≤n−1 that list has no repeated residue modulo (2(n+1)). Any negative-index term has its positive opposite index present in the list and cancels. Likewise a term with index >n+1 reflects negatively to index (2(n+1)-j), also present, and cancels. Terms at indices 0,n+1 vanish. Remaining coefficients are 0 or 1, all on the parity class i+k.

Apply this to n=2d_i and fold the ordinary path under reflection (i↦2d_i+1-i), using basis (w_i=e_i+e_{2d_i+1-i}) for 1≤i≤d_i. The restriction of (A_n) is exactly the endpoint-loop path (T_{d_i}) (the two middle vertices are paired, hence the loop). Restricting (P_k(A_n)) in this basis folds two column values for each matrix coefficient; the reflected columns have opposite parity, hence at most one contributes. The entries are still 0 or 1. All this is exact integer linear algebra and does not rely on averaging by 2.

## 2. Coprime-degree field action and rank transfer

The characteristic polynomial of (T_{d_i}) is (P_{d_i}-P_{d_i-1}), by the tridiagonal determinant recurrence starting from the loop end. For d_i=5,6,11,23 this polynomial is irreducible modulo 2; the explicit verifier checks (x^{2^{d_i}}equiv xpmod f) and gcd(f,x^{2^j}-x)=1) for 1≤j≤floor(d_i/2), using only exact binary polynomials. Each T is real symmetric, so the d_i real matrices are simultaneously diagonalizable. Modulo 2 their monic-degree basis spans the entire multiplication representation of (F_{2^{d_i}}), as the irreducible characteristic polynomial is also minimal.

For d=30 use factors d_i=5,6; for d=330 add 11; and for d=7,590 add 23. Let the probe matrices be every Kronecker product of one selected basis matrix per factor. There are exactly d such d×d coefficient matrices and every entry is still 0 or 1; the all-P0 product is the identity. Over R the matrices diagonalize in the tensor product of the separate real bases. Thus the probe tensor on m inner lanes has rank ≤dm, and its identity slice gives equality (also over C). Modulo 2, the factor extension degrees are pairwise coprime. Their tensor product is the field (F_{2^d}) (irreducible degree d_i remains irreducible over the other factors' compositum because the degrees are coprime). The probe span is precisely its multiplication action. Apply F250 to get the claimed binary lower on that same coefficient tensor.

The construction uses no 1/2, denominator or modulo-dependent change in the original probes; only the proof of the real rank uses a real eigenbasis. The binary field-action argument charges exact ordered products over the base field. No publication.
