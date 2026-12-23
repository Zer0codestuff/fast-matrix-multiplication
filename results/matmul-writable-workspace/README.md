# Writable-space lower bounds for arithmetic-optimal matrix multiplication

An exact square matrix multiplication schedule with read-only inputs and write-only final output cannot attain the optimal arithmetic exponent using a polynomially smaller writable workspace. More precisely, for \(N\times N\) multiplication over any field, suppose a fixed formal scalar arithmetic schedule holds at most \(S\) writable words (\(1\le S\le N^2\)). Then its arithmetic work \(W\) satisfies the finite bound
\[
           W \ \ge\ c\,\frac{N^3}{\sqrt S}
                     \exp\!\left(\frac{(\log S)^2}{16\log N}\right)
              \qquad(N\ge2).                                           \tag{1}
\]
Thus \(S=N^{\mu+o(1)}\) costs \(W\ge N^{3-\mu/2+\mu^2/16-o(1)}\). In particular work \(N^{9/4+o(1)}\) needs \(N^{2-o(1)}\) writable words. The extra exponential factor in (1) is polynomial in \(N\) when \(S=N^\mu\) for fixed \(\mu>0\). This is an arithmetic-work lower bound, not an input-query bound. It does not assert equality in (1) at intermediate square workspace. For rectangular shapes the general formula below is sharp when both exterior tile dimensions can cover the inner dimension; it gives an exact work/workspace frontier in that regime. The [sustained-space bound](sustained/README.md) shows that arithmetic-optimal square schedules also spend a polynomial number of operations with nearly quadratic live workspace, rather than only reaching a high peak.

The schedule may take arbitrary read-only input values at any time, with no price assigned to reads, store rational intermediate scalars using division, and recompute arbitrarily. Each prescribed scalar output is emitted once as its exact final value and cannot be reread or partially accumulated after emission. No writable input/output space or other spill device is allowed. No restriction is imposed on the order of the output coordinates. Formal correctness means equality as rational functions over the input field, including in small characteristic. The lower bound measures scalar arithmetic operations, not bit-space or abstract query complexity.

## 1. Border rank of \(d\) independent output readers

Let \(M_{r,k,s}\) denote the ordinary tensor for an \(r\times k\) by \(k\times s\) product. Write \(\omega(a,b,c)\) for the current exact ordinary rectangular exponent (same in every characteristic). For real \(1\le d\le rs\) put
\[
 B_{r,k,s}(d)=
    \min_{\substack{1\le u\le r,\ 1\le v\le s\\uv=d}}
      \exp\!\big(\omega(\log u,\log k,\log v)\big).
\]
The exponents are homogeneous in the three logarithms. For every \(d\)-dimensional subspace of the output dual, the projected tensor has geometric border rank at least \(B_{r,k,s}(d)\). Here \(d\) is integer in the projection statement.

Put the basis of output readers in echelon form in row-major order. Scale the left input's \(i\)-th row and right input's \(j\)-th column by independent powers whose sum is the coordinate weight \(si+j\), using zero-based indices. Divide each output-reader row by the power at its pivot. The family for \(t\ne0\) is tensor-equivalent to the original projected product. It has polynomial limit the coordinate mask of the \(d\) independent pivots, because every tail coordinate in a row has strictly higher weight. Thus it suffices to treat a coordinate mask.

Take the \(h\)-th tensor power of such a mask. It has \(d^h\) entries inside an \(r^h\times s^h\) output grid, still with full inner length \(k^h\). Group the nonempty output rows by dyadic degree. A bucket contains at least \(d^h/(1+\lfloor h\log_2 s\rfloor)\) edges. If its smallest dyadic degree is \(v_h\) and it has \(u_h\) rows, crop every row to exactly \(v_h\) neighbors. Then
\[
   \frac{d^h}{2(1+\lfloor h\log_2 s\rfloor)}
       \ \le\ u_h v_h\ \le\ d^h,\qquad
       1\le u_h\le r^h,\quad1\le v_h\le s^h.
\]
Each row summand has its own left input and output slots. Only the right matrix is shared. A permutation of its columns on that shared leg sends this row tensor to the same fixed \(1\times k^h\) by \(k^h\times v_h\) row product, with unused coordinates zero. Apply [Baitian Li's untwisting theorem, Theorem 2.1](https://arxiv.org/html/2611.04175v1): after removal of the row-dependent shared-leg isomorphisms the semidirect sum is exactly the dense \(M_{u_h,k^h,v_h}\), and it is an asymptotic restriction of the masked tensor. These are row-dependent permutations on the entire shared ambient leg, not a simultaneous physical remapping or an ordinary exact restriction of one copy.

Thus if the original projected tensor has border rank \(b\), then \(b^h\) bounds the asymptotic rank of the dense \(M_{u_h,k^h,v_h}\) from above, by equality of asymptotic geometric border rank and asymptotic rank. For fixed integer dimensions this rank is \(\exp(\omega(\log u_h,\log k^h,\log v_h))\), considering all tensor powers of that fixed format in the exact rectangular exponent theorem. For example one can take the size parameter \(2^q\) and logarithms to base two, with no rounding issue at integer dimensions. Divide logarithms by \(h\), use compactness of the normalized exterior logs and the product bound, and take a convergent subsequence. Continuity of \(\omega\) proves the stated finite lower bound; shifting the dyadic bucket factor to tensor powers has removed its logarithmic loss. We did not assume finite ordinary rank equals border rank.

When \(r=s=k=N\), for exterior logs with fixed sum \(\log d\), symmetry and convexity of \(\omega\) minimize it when they are equal. Convexity also follows from tensor composition and continuity. In the exact rectangular formula the equal exterior logarithms \(q=(\log d)/2\) obey \(0\le q\le\log N\). Hence
\[
       B_{N,N,N}(d)
       = N\sqrt d\exp\!\left(\frac{(\log d)^2}{16\log N}\right).          \tag{2}
\]
For \(r\ge s\) the minimizing exterior logs in general are
\(a_d=\log d-c_d,\ c_d=\min(\log s,\tfrac12\log d)\), by the same constrained balancing. Also \(B(d)\) is nondecreasing: decreasing an exterior length is tensor restriction; one can reduce the product of any feasible larger dimensions to any smaller \(d\). Monotonicity applies to real logarithmic exponents by padding/taking powers and continuity.

## 2. Final-output epochs and the live mixed state

For \(S\le rs/4\), split the chronology into complete epochs of \(2S\) final output emissions, discarding the remainder. There are at least \(rs/(4S)\) complete epochs. Use a single generic basepoint for all inputs, working over a rational function field extension so all primal divisors are nonzero. Vary the left and right input uniformly with two square-zero parameters \(\epsilon,\delta\), respectively. Read-only raw inputs, including those read mid-epoch, have no mixed coefficient. The joint Taylor coefficient of an epoch's output values of \(\epsilon\delta\) is their literal matrix product tensor.

At the start of an epoch at most \(S\) old writable words can carry mixed coefficients. Treat these mixed coefficients as formal external sources for this calculation, independent of how they were computed. Within the epoch, the mixed part of each gate is the linear propagation of the operand mixed parts plus fresh terms that multiply a left first derivative by a right first derivative. A product gives two such terms; a quotient \(f/g\), with primal \(g_0\ne0\), gives at most three:
\[
 -g_0^{-2}(f_X g_Y+g_Xf_Y)+2f_0 g_0^{-3}g_Xg_Y .
\]
Addition and subtraction have none. All first variations of all live words are linear forms on the respective external inputs. Messages are not needed for this proof: an emission computes no new mixed products and cannot supply future input; rereading a raw input supplies no mixed part. Apply linear propagation through this epoch's actual schedule, including overwritten words via ordinary chronological SSA labels. The \(2S\) final emitted mixed outputs then have just \(S\) possible linear propagation vectors for the old mixed words plus a rank-\(\le3W_{\rm epoch}\) contribution from the fresh terms.

Intersect the \(2S\)-dimensional output-reader space with the annihilator of those at most \(S\) propagation vectors. Choose an \(S\)-plane in the intersection. Its true mixed tensor is now computed solely by the fresh terms, so §1 gives \(3W_{\rm epoch}\ge B_{r,k,s}(S)\). This holds for every complete epoch separately even with extensive recomputation, reuse of first derivatives, or repeated raw reads. Summing yields
\[
                       W\ge c\,\frac{rs}{S} B_{r,k,s}(S).                \tag{3}
\]
For \(rs/4<S\le rs\), take the global mixed form, with no old words; ordinary asymptotic rank is at least \(B_{r,k,s}(S)\) by monotonicity and the whole-product formula, and \(rs/S\le4\) absorbs the count. Combining (2) and (3) proves (1).

## 3. Sharp consequences

Let the physical row, inner and column lengths be of order \(N^a,N^b,N^c\), with \(a\ge c\) (transpose labels if needed). Workspace \(N^{\mu+o(1)}\), \(0\le\mu\le a+c\), has work exponent at least
\[
 a+c-\mu+\omega\big(\mu-\min(c,\mu/2),\ b,\ \min(c,\mu/2)\big).           \tag{4}
\]
If both tile exterior exponents \(u=\mu-\min(c,\mu/2)\) and \(v=\min(c,\mu/2)\) are at least \(b\), (4) is attained. Partition the output into \(N^u\times N^v\) disjoint tiles (edge tiles can be padded). For each read the corresponding full-inner operands into writable scratch. Their three mode sizes are at most \(N^\mu\), including the output tile. Apply a fixed-base exact ordered bilinear recursion of arithmetic exponent arbitrarily close to \(\omega(u,b,v)\): sequentially build one child's two operands, recurse, and accumulate in the local writable tile, using only a geometrically decreasing sum of live mode sizes. Constant dimensions cause no problem since any nonconstant mode decreases geometrically; the all-constant case is literal fixed work. The original operands are read-only and the external outputs are emitted only after the tile finishes. The number of tiles has exponent \(a+c-\mu\); choosing fixed bases at any resource slack gives the exact stated exponent frontier.

For symmetric exterior \(a=c\) with thin inner \(0<b\le a/2\), the unconstrained work exponent is \(2a\). Equation (4) is strictly greater than \(2a\) below \(\mu=4b\), and exact optimum work is attainable at \(\mu=4b\). Indeed for balanced tile sides \(p=\mu/2\ge b\), the exponent excess over \(2a\) is \([(2b-p)_+]^2/(4b)\); for \(p\le b\) it is \(b-p+p^2/(4b)>0\). At the ordinary square endpoint \(a=b=c=1\), this argument yields the finite bound (1) and the near-quadratic necessary writable space for optimal work; no matching upper is claimed at smaller square \(S\).

## Comparators and replay

[Virginia Vassilevska Williams, *The exponents for rectangular matrix multiplication are also tight*](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf) supplies the exact exponent, not this memory lower bound. [Beame–Kornerup–Whitmeyer, SIAM J. Comput. 2026](https://homes.cs.washington.edu/~beame/papers/quantum-matrix.pdf), Thm. 5.1 and classical antecedents, bound the *query* tradeoff \(N^3/\sqrt S\) (with word/bit normalization); unrestricted local gates between reads in that model are not charged as ordinary scalar arithmetic. Their matching query algorithms do not imply matching arithmetic work. [Dumas and colleagues, *Fast in-place accumulation*](https://www.sciencedirect.com/science/article/abs/pii/S0747717125001051) allows writable input and output and is therefore a different workspace model. The [exact cache frontier](https://github.com/Zer0codestuff/fast-matrix-multiplication/tree/9de4388b4e143edf340c5334c56f55200302812f/results/dense-matmul-communication) has writable slow memory, unlike the read-only/write-only model here. The spectral output-mask mechanism is related to the spatial output-box argument, with the old Li theorem and a different time-epoch boundary. [Dayton and Baker, Partial Strassen](https://arxiv.org/abs/2610.08929) analyzes and tests a particular recursive schedule, rather than bounding arbitrary formal arithmetic schedules. No result here concerns arbitrary pointwise finite-field programs or bit packing, and the arithmetic exponent itself is prior work.

Run `bash replay.sh` for the integer bucket and epoch checks, the mixed-division fixture and the sustained-space segment checks. The asymptotic geometry and power argument are proved above.

