# D853–D855 — A sharp square-root ancilla law for trace-lifted DPS48

## Result and scope

Fix the public real-coefficient 4-by-4 rank-48 DPS tape. For \(N=4^k\), \(k\ge1\), let \(s\) be the least power of four at least \(\sqrt{k}\). There is an explicit randomized bilinear recursion using \(s\,48^k\) nominal real scalar products and \(O(s\log(2s)\,48^k)\) scalar linear operations. It computes the exact real matrix product with zero rounding and, with exact linear stages and conditional centered leaf variance parameter \(w^2\), satisfies
\[
  \bigl(\mathbb E\|\widehat C-AB\|_F^2\bigr)^{1/2}
  < \frac{2.61}{\sqrt{s+2}}\,w\|A\|_F\|B\|_F(\sqrt2)^k .
\]
Under true independent adjacent binary SR (normal, unrestricted exponent range, \(w\le1/16\)), this algorithm has matching worst-input order for \(s\asymp\sqrt{k}\). More strongly, in this **fixed vector-lift architecture with the stated iid central design and final leaf twirl**, a uniform \(O(2^k/(s+2))\) normalized variance bound requires \(s=\Omega(\sqrt{k})\). No lower is asserted for other algorithms, alternative coupled schedules, or general roundoff. In particular this is a numerical-stability/cost tradeoff, not a new scalar bilinear rank, lower bound on multiplication, same-product-count comparison, or hardware timing claim.

All linear stages can also round (D855) at a higher precision parameter \(v^2\). Keep signs, scalings by powers of two, and permutations exact. Put \(s=4^h\), \(D_s=2(h+1)+8\) and \(\epsilon=(1+v^2)^{D_s}-1\). If \(0<w\le1/16\) and \(\epsilon \le w^2/(56684(s^2+2))\), the same expression bounds RMS with constant 3.01 in place of 2.61, with unchanged operation counts. This imposes \(O(\log s+\log\log(2s))\) extra significand bits in the linear stages, not equal precision. Multiplication rounds the exact product of its supplied operands, without prior input re-quantization. Scope of the unbiased independent arithmetic as in D852.

## 1. D853: Use a vector pairing in place of a matrix ring

A child A-input entry is now a row vector of length \(s\); each B-input entry is a column vector of length \(s\). Scalar output contracts the common physical inner index and this ancillary vector index. Start with \(A_{ij}e_1^\top,e_1B_{ij}\), preserving the input norms; initial ancilla pairing gives AB. For the unrotated DPS formula with real coefficients, the identity for paired vectors follows by applying the scalar bilinear identity separately to each ancillary coordinate and summing. The formula can therefore recursively accept any pair of rectangular arrays of such vectors. At each macro apply the D851 independent external signed scalar block permutations \(R,T\); on the current radix-four contracted physical index and ancilla together apply the central \(D=4s\) orthogonal matrix
\[
  H = L U,\qquad
  L\text{ uniform signed permutation};\quad
  U=I\text{ with prob. }2/(D+2),\quad
  U=\text{normalized Walsh with uniform column signs otherwise}.
\]
Thus the wrapped pair is \(RAH^\top,HBT^\top\), with untouched remaining intra-block digits, and the scalar output is undone by \(R^\top(\cdot)T\). The exact pairing across the expanded contracted index is invariant under \(H\); there is no noncommutativity assumption, or need for square \(s\times s\) leaves. At the final leaf use the length-\(s\) version of the same axis/Walsh basis mixture on both vectors before their ordinary inner product. The expected sum of squared component products at the leaf is
\((\|x\|^2\|y\|^2+2(x^\top y)^2)/(s+2)\), as in D851, at exactly \(s\) nominal real products. It could also skip the twirl and bound the leaf by just \(\|x\|^2\|y\|^2\). All Walsh bases are exactly dyadic before the explicitly allowed arithmetic rounding. The fast Walsh kernels cost \(O(s\log(2s))\) operations per scalar block location of the unexpanded DPS recursion; geometrically summing the original \(16^j\) locations at nodes with \(j\) levels remaining over \(48^{k-j}\) nodes yields the cost claimed above.

Without the new argument, the D851 single-step proof gives the same worst Frobenius energy factor \(2+1/(2s+1)\), and a constant relative factor over \(k\) levels would use \(s\asymp k\). D854 replaces this pointwise worst-case iteration by a coupled two-energy estimate.

## 2. All partial pairings of future digits

Consider a current node \(A,B\) with several remaining physical radix-four digits. Use ordinary squared norm product \(E(A,B)=\|A\|_F^2\|B\|_F^2\) of the real vector arrays. For **any subset** \(J\) of its remaining physical inner digits, define \(I_J(A,B)\) as the squared Frobenius norm of the pairing that contracts the ancilla and all digits in \(J\), leaving separate copies of the uncontracted inner digits and both outer indices. In particular \(I_\varnothing\) pairs only the ancillary vectors; with no digits left it is the squared exact scalar inner product. In all cases \(0\le I_J\le E\): reshape the contracted \(J\) digits and the ancilla as the one inner dimension of an ordinary matrix multiplication, with all remaining degrees of freedom as outer indices, then apply the Frobenius product bound.

Call the current first digit \(d_0\). For any subset \(J\) of the **remaining digits after this one**, group by all external modes and uncontracted intra-block modes. For each such group of fixed indices, let \(M\) be the \(D\times D\) matrix whose row indexes the current central digit plus ancilla in A, and whose column indexes their independent copies in B, and sum over only the matching \(J\) digits. Thus \(M=\sum_{q_J} x(q_J)y(q_J)^\top\); concrete free indices include the two outer physical indices, outer intra-block indices, and one copy in each input of each uncontracted future digit. There is one \(M\) for each setting of these free indices. There are two identities/inequalities valid before any macro rotation:
\[
 \sum_M(\operatorname{Tr}M)^2=I_{J\cup\{d_0\}}(A,B),\qquad
 \sum_M\|M\|_F^2\le E(A,B).
\]
The trace identifies exactly the current physical and ancillary copies. The inequality contracts only the \(J\) digits: concatenate all other coordinates (including both still-unpaired current digits and their own ancillary copies) as the **two outer** modes of an ordinary reshaped matrix product. This yields the common Frobenius product bound, with no factor \(4^{|J|}\). It is important not to bound a partial trace of \(I_\varnothing\) by simply losing a factor four at each transition.

## 3. The arbitrary-matrix second twirl

Let \(D=4s\), \(H_+=(D-1)(D+2)/2\) be the real traceless symmetric dimension, \(H_-=D(D-1)/2\) the skew dimension. For an arbitrary real matrix \(X\) write \(X_0^+\) for its traceless symmetric part and \(X^-\) for its skew part. For arbitrary real \(M,C\), the specified finite central design yields
\[
 \mathbb E \langle HMH^\top,C\rangle^2
  = \frac{(\operatorname{Tr}M)^2(\operatorname{Tr}C)^2}{D^2}
   +\frac{\|M_0^+\|_F^2\|C_0^+\|_F^2}{H_+}
   +\frac{\|M^-\|_F^2\|C^-\|_F^2}{H_-}.
\]
Indeed independent scalar signs isolate unordered off-diagonal pairs and kill diagonal/off-diagonal cross terms. Permutations equalize all pairs; switching the preimages of a pair preserves the symmetric term and reverses the skew term, hence kills the mixed symmetric/skew covariance. Every skew matrix is already off-diagonal, yielding \(1/H_-\). For the symmetric component split scalar, traceless diagonal, and symmetric off-diagonal; after signed permutation these contribute via the Frobenius projections as in D851. Independently mixing U makes the expected squared traceless diagonal norm \(2\|M_0^+\|^2/(D+2)\), by the exact fourth row moment of the axis/Walsh mixture. This is precisely \((D-1)/H_+\) of the squared traceless symmetric energy; the rest is shared by the \(H_-\) symmetric off-diagonal dimensions. Orthogonality to the scalar diagonal part and the fact the skew part has zero diagonal complete the proof. Only this second moment law of conjugation is used, not a claim that the finite sampler is Haar in all polynomial degrees.

For the \(i\)-th DPS product and fixed outer physical row/column pair \(r,t\), let \(u\) be row \(r\) of \(U_i\) written as a column, \(v\) be column \(t\) of \(V_i\). Its pairing test is \(C=(uv^\top)\otimes I_s\). In the squared pairing of the output child arrays, outside signs eliminate all cross terms between distinct outer physical source pairs; after their independent uniform permutations each \(r,t\) test is averaged with coefficient \(1/16\). Hence for every \(J\) the mean weighted \(I_J\) on the children is \(1/16\) of the sum of those twirled squares over \(i,r,t,M\), weighted by \(c_i=\|W_i\|_F^2\). This follows by expanding the two encoder linear forms before contracting the ancilla and \(J\): in each \(M\) the \(J\) sum precedes the orthogonal twirl. The fixed dyad test is common across that sum because the \(U_i,V_i\) filters only use the current radix-four physical indices.

For the pinned tape \(\Phi=512,\Psi=192\). Sum the test matrices over \(i,r,t\), with weights \(c_i\). The resulting three squared masses are
\[
 192s^2,\quad
 s((\Phi+\Psi)/2-\Psi/4)=304s,\quad
 s(\Phi-\Psi)/2=160s
\]
for squared trace, traceless symmetric norm, and skew norm, respectively. To see the symmetric and skew terms directly, for a real rank-one dyad the corresponding energy before subtracting scalar trace is half the sum/difference of \(\|u\|^2\|v\|^2\) and \((u^\top v)^2\); the expansion multiplies these two values by \(s\). Also \(304/H_+\ge160/H_-\) for \(D\ge4\). Then §2 and the twirl give the **uniform setwise transition**
\[
  \mathbb E\sum_i c_i I_J(A_i,B_i)
 \le \frac{19s}{H_+} E(A,B)+\frac34 I_{J\cup\{d_0\}}(A,B).
\]
Meanwhile the scalar Frobenius calculation of D851 with ordinary trace-one inner Grams is the **exact** conditional transition
\[
  \mathbb E\sum_i c_i E(A_i,B_i)
   = (2-1/H_+)E(A,B)+(4s/H_+) I_{\{d_0\}}(A,B).
\]
For the latter formula, the normalized inner Grams of the vector arrays have ordinary trace one instead of normalized trace one; the variable \(\tau\) of D851 is now \(s I_{\{d_0\}}/E\). This can also be checked directly from the three-dimensional orthogonal decomposition: the central tests of the squared input norms are \(X_i\otimes I_s,Y_i\otimes I_s\); only the symmetric sector enters.

## 4. D854: Lyapunov upper and a genuine transfer-matrix obstruction

At depth \(l\), define \(P_l\) to be the expected path-weighted sum of E over all nodes. For a common subset of remaining digit positions, define the analogous expected weighted sum of \(I_J\); let \(T_l\) be the maximum of these numbers over all subsets. The max is **outside** the expectation and the sum over paths. Local weights are the \(c_i\) from §3, and all nodes at that depth have the same residual digit index set. For every chosen future subset J, the node-by-node bound of §3 lifts to the same parent subset \(J\cup\{d_0\}\) at every node. Consequently, with \(P_0=E(A,B)\) and \(T_0\le P_0\),
\[
 P_{l+1}\le2P_l+(4s/H_+)T_l,\qquad
 T_{l+1}\le(19s/H_+)P_l+\tfrac34 T_l .
\]
Let \(\beta=16s/(5H_+)\). Exactly \((4s/H_+)+3\beta/4=2\beta\), so \(P+\beta T\) has growth factor at most \(2+304s^2/(5H_+^2)\le2+19/(20s^2)\), since \(H_+\ge8s^2\). Also \(\beta\le2/(5s)\). Thus if \(s\ge\sqrt k\), \(P_k\le(7/5)e^{19/40}2^kP_0\). Independent exact-linear leaf innovations add under squared path weights; apply the leaf energy cap \(3/(s+2)\) of §1. Taking roots gives the constant 2.61.

For the **lower on this schedule**, use pure real input \(E_{00}^{\otimes k},E_{00}^{\otimes k}\) embedded with ancillary \(e_1\) at both inputs. Deeper child arrays always have pure untouched physical suffix \(E_{00}\) powers and an arbitrary current pair of ancillary vectors; every pending physical subset J has the same \(I_J=(x^\top y)^2\) at such a node. Each nonzero test matrix \(M\) in §2 is itself rank one, with
\[
 \|M_0^+\|^2=E/2+(1/2-1/D)I,\qquad
 \|M^-\|^2=(E-I)/2.
\]
Thus \(P,I\) follow exactly the positive matrix
\[
 K_s=\begin{pmatrix}
 2-1/H_+ & 4s/H_+\\
 \frac{s}{32}(304/H_+ +160/H_-) &
 \frac34+\frac{s}{16}\left(\frac{304(1/2-1/D)}{H_+}-\frac{80}{H_-}\right)
 \end{pmatrix}.
\]
All entries are positive for powers of four: at \(s=1\) the two rows both are \((17/9,4/9)\); for \(s\ge4\) the bracket in the lower right is nonnegative. The Perron eigenvalue \(\lambda_s\) is at most the general Lyapunov cap and at least \(2+1/(5s^2)\). For the latter, write entries \(a,b,c,d\) rowwise. Then \(8s^2\le H_+\le9s^2,\ H_-\le8s^2\), \(bc\ge121/(162s^2)\), \(d\ge0\). At \(x=2+1/(5s^2)\) the product \((x-a)(x-d)\) is at most \((1/5+1/8)(11/5)/s^2<121/(162s^2)\). Thus \(x\) lies strictly below the larger root. As \(s\) grows, \(a=2-1/(8s^2)+O(s^{-3})\), \(b=1/(2s)+O(s^{-2})\), \(c=29/(16s)+O(s^{-2})\), \(d=3/4+O(s^{-1})\); using \(\lambda_s=a+bc/(\lambda_s-d)\) gives \(\lambda_s=2+3/(5s^2)+O(s^{-3})\).

The eigenvector \((1,q)\) can be taken with \(0<q\le1\). For example \(K_s\) preserves the cone \(0\le I\le P\), since for every feasible pure input ratio \(I/P\), each exact child has \(I_i\le E_i\); for \(s\ge4\) every ratio is feasible by choosing two ancillary directions, and \(s=1\) is immediate. The fixed positive ratio hence lies in the cone, and coordinatewise comparison from \((1,1)\) gives \(P_k\ge\lambda_s^k\). The final leaf twirl contributes at least \(P_k/(s+2)\) to the normalized weighted sum of squared scalar products. The D851 complete-cell true-SR argument applies with these vector leaves: averaging one common B scale \(\zeta\in[1,2]\) retains at least \(3/64\) of the relative \(w^2\)-variance for each nonzero leaf product, and exact linear reconstruction sums all their nonnegative squared weights. Hence some real scaled pure input has normalized output variance at least \(3\lambda_s^k/(64(s+2))\). In particular scaling \(s=o(\sqrt{k})\) cannot give a uniform \(O(2^k/(s+2))\) bound in these same independently drawn bases. This lower does not apply to arbitrary orientation laws, error models, quantizers, or other algorithms. It is not a claim that the general upper eigenvalue is exactly \(\lambda_s\) for every input.

## 5. D855: Finite-precision linear stages, with the same square-root cost

Use D852's unbiased-encoder proof and rational SLP caps \((19173,56670)\), now for scalar arrays of ancillary vectors, without normalized trace or ring matrices. Its bounds extend here unchanged: individual linear intensity estimates are sums over vector coordinates (ordinary Frobenius), and **every** partial pairing is an ordinary reshaped matrix product with unit Frobenius gain on the product of its input norms. In particular for each \(J\) the change in \(I_J\) after rounded instead of exact child encoders is nonnegative and at most \((\epsilon b_{1i}+\epsilon^2 b_{2i})E\) in expectation: apply the three pairwise orthogonal centered perturbations of D852 to that same reshaped matrix product. The scalar output recursion's innovation bound can be unfolded using local weights \(c_i+15\epsilon\) and a node forcing at most \(56670\epsilon E\), rather than inserting a pointwise \(M_{j-1}\): this follows from conditional child unbiasedness, variance decomposition for output reconstruction, and the \(15\)-cap on the absolute path Gram of the published P-map. The \(15\epsilon\) extra weight on each child multiplies at most its expected \(E\), both for our P-state and for any \(I_J\) state. Therefore each transition of the pair \((P,T)\), now with the larger path weights and actual rounded inputs, acquires at most another \(19173\epsilon P\) of upward increment in its right-hand side. The same choice of \(\beta\) gives a growth bound
\[
  g=2+\frac{19}{20s^2}+26843\epsilon .
\]
At a leaf, D852's vector-length-\(s\) argument gives coefficient at most \(3w^2/(s+2)+14\epsilon\). The chosen \(D_s\) bounds both encoding/reconstruction linear depths and the final length-\(s\) balanced sum depth. Sum all node forcings against \(P_l\le(1+\beta)g^lP_0\). Since \(g-1\ge1\), the conditional-variance upper over the whole tree is at most
\[
 (1+\beta)g^kP_0\left(\frac{3w^2}{s+2}+56684\epsilon\right).
\]
By the stated precision condition the parenthesis is at most \(4w^2/(s+2)\); \(k\le s^2\) gives \((g/2)^k\le\exp(19/40+1/1024)\). With \(1+\beta\le7/5\) this yields 3.01. The sufficient precision can use \(v\le w/\sqrt{113368(s^2+2)D_s}\) as before. No finite-v lower or extra-precision necessity claim follows.

## Exact replay and context

See verify_D854_coupled_vector_lift.py and verify-D854-coupled-vector-lift.json. The latter records 6,528 literal signed-Walsh tests on arbitrary nonsymmetric matrices, 768 individual dyad tests for the three aggregate sector masses, 4,352 literal contractions covering both choices of one future-digit subset in a genuine \(s=4\) fixture, 4,096 checked Brent coefficients, and exact rational controls of the Perron and Lyapunov inequalities. D852 supplies the separate exact arithmetic-path and butterfly certificate. Finite tests are regressions, not the proof for arbitrary dimensions.

The original tape is [Dumas–Pernet–Sedoglavic DPS48](https://arxiv.org/abs/2603.18699v3) with the public coefficients pinned in D819; outer signed-gauge randomization is prior to this work, e.g. [Malik–Becker RandABC](https://arxiv.org/abs/1905.07439). Dyadic Walsh orthogonality and the sphere moments themselves are not novel. The scope of the contribution here is the vector realization and coupled partial-pairing analysis and its forced quadratic ancilla scale for this fixed roundoff-reducing architecture.

