# Exact dyadic upper-flat orthogonal transform

This lemma supplies the dimension-preserving real orthogonal frame in [COVARIANCE.md](COVARIANCE.md). Only the transform construction and exact common-scale application are asserted here. Nonorthogonal gauge preparation and complete finite-word contraction costs are separate.

## 1. Deterministic upper-flat dyadic orthogonal matrices with fast application for every dimension

**Claim.** For every integer $n\ge1$ there is an exactly orthogonal real matrix $Q_n$ with entries in $\mathbb Z[1/2]$, common denominator a power of four at most $n$, having
$$\max_{i,j}|(Q_n)_{ij}|\le 6/\sqrt n.$$
Both $Q_n$ and $Q_n^T$ apply in $O(n\log(n+1))$ signed additions and power-of-two shifts. This makes no lower bound on the absolute entries, no claim of a Hadamard matrix of every order, and does not improve the unrestricted real-entry max bound (e.g. normalized DCT). The exact dyadic, dimension-preserving, fast factorization is the point.

Let $q=4^k$ be the largest power of four not exceeding $n$, $n=tq+r$, $1\le t\le3$, $0\le r<q$. Partition a vector into $t$ full blocks of size $q$ and residual blocks of sizes powers of four from the base-four expansion of $r$ in decreasing sizes. Call this first layout $\mathscr P_1$. Each residual block is aligned in the integer interval $[0,r)$, in coordinates relative to the beginning of the residual: all earlier block sizes are multiples of its size. Use the usual normalized Sylvester matrix $H_d/\sqrt d$ on each block of dimension $d=4^j$; its normalization $2^{-j}$ is dyadic. Denote the direct block action by $W_1$.

For a second layout $\mathscr P_2$, swap the first $r$ positions of the first full block with the residual $r$ coordinates, preserving their local order. The first large block now has the original tail in local positions $[0,r)$ and the original first-block suffix in positions $[r,q)$. Its remaining large blocks agree with the first layout. The small second-layout blocks occupy the original first prefix in exactly the same base-four partition. Call its normalized block transform $W_2$. Both are symmetric orthogonal operators on the original coordinate labels (permutations only specify block membership and within-block order).

The intersections of the two layouts are explicit. Each small block of either layout lies wholly in the first large block of the other, aligned as just described. The other full blocks coincide. The intersection of the first two large blocks corresponds to their identical local suffix $[r,q)$; partition it into aligned power-of-four chunks, by successively taking the largest aligned chunk available from the left. If $r>0$, there are at most three chunks of each size $4^j<q$: the starting position's four-adic valuation increases after at most three such steps and the right endpoint is a multiple of all successive powers. If $r=0$ this is one whole block of size $q$. Each intersection chunk is aligned in both participating blocks, and its low index bits in each participating local label identify the same chunk offset.

On every such chunk of length $4^j$ assign the deterministic sign at offset $x=(x_0,\dots,x_{2j-1})\in\{0,1\}^{2j}$ given by
$$ d(x)=(-1)^{x_0x_1+x_2x_3+\cdots+x_{2j-2}x_{2j-1}}.$$
Let $D$ be the diagonal matrix of those signs. The elementary identity
$$
\left|\sum_{x\in\{0,1\}^{2j}}d(x)(-1)^{a\cdot x}\right|=2^j
$$
follows by factoring into pairs of bits, each of whose four-term sums is $\pm2$. This identity is just elementary real Walsh analysis used for numerical transforms.

Define $Q_n=W_2 D W_1$. It is exactly orthogonal and has common denominator at most $2^{2k}=q$. A coefficient between an input block of size $u$ and an output block of size $v$ is a sum over their intersection. On a chunk of length $d$, the product of the two restricted Walsh characters is one character on the offset bits times a constant sign. The identity above makes that chunk's contribution exactly $\pm\sqrt d/\sqrt{uv}$. For a full-small intersection or a coincident large block this has magnitude $1/\sqrt q$. For the common large suffix with $r>0$, the triangle bound is
$$
 \frac{1}{q}\sum_{\text{suffix chunks}}\sqrt d
 \le \frac{3}{q}\sum_{j=0}^{k-1}2^j < \frac{3}{\sqrt q}
 \le \frac{6}{\sqrt n}
$$
where $n<4q$. If $r=0$ the whole chunk gives $1/\sqrt q$. Disjoint blocks contribute zero. This proves the claimed entry bound for every $n$ including $n=1,2,3$ (there $q=1$). The fast algorithms consist of two block Walsh-Hadamard passes and one sign multiplication; the transpose reverses them.

**Integer width.** On input an integer vector of absolute values $<2^p$ times a common rational scalar $\gamma$, one normalized block pass can use common output scalar $\gamma/2^k$: perform unnormalized signed sums on a block $4^j$ and left shift the output integer by $k-j$. The maximum integer magnitude after this pass is at most $q2^p$. Two passes therefore use scalar $\gamma/q$ and at most $p+2\lceil\log_2 n\rceil+O(1)$ signed numerator bits, also sufficient for the butterfly intermediates. Reversing uses the same bound. Constantly many passes on the two legs of a matrix use $O(N\log(N+1))$ additions for $N$ entries and $p+O(\log N)$ numerator bits. No arithmetic with irrational rotation coefficients, padding coordinates or dimension-dependent noise degrees of freedom is needed.

Prior: [Jaming–Matolcsi](https://arxiv.org/abs/1505.03668) studied flat orthogonal matrices; the normalized DCT gives a real upper-flat transform in arbitrary dimension. [Dao-AILab fast Hadamard](https://github.com/Dao-AILab/fast-hadamard-transform) pads non-power-of-two input widths; [WUSH](https://proceedings.mlr.press/v306/chen26z.html) and practical matched rotations are prior. The new claim here is the exact dyadic, dimension-preserving construction with two block Walsh passes. The unmodified source verifier also exercises additional exact finite-word arithmetic fixtures; this appendix asserts only the independently reviewed transform lemma.
