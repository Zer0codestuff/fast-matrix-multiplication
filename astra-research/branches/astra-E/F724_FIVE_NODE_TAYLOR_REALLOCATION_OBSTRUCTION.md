# F724. A five-node first-order reallocation cannot amplify the triangular upper witness

Negative for one explicitly identified interpolation gauge, not for general APA schemes. It addresses a nonlocal reallocating strategy one could try after F722.

Let the masked triangular target on width t have outputs (a x+b y+d w, c x+d y, c w), with common a,b,c,d and t-coordinate vectors x,y,w. Work in characteristic zero (only this statement is intended). Take the five fifth roots z_i, z_0=1, and force the first factors of all products in packet i to be
  ε²a + ε²z_i b + z_i² c + z_i³ d.
For each i≠0, allow an arbitrary 3t×3t matrix Q_i(ε) of rank≤t over the Laurent field as its paired map, of valuation at least −2. At node 0 allow Q_0 of rank≤u and valuation at least −1. Thus the four full packets carry the entire ε^-2 leading contribution, and node 0 is an optional low-rank correction of lower pole order. There is no locality restriction on the paired matrices within a packet. Suppose their sum with the indicated first factors approaches the full triangular target. **Then u≥t.** This gauge cannot realize the target with 4t+1 for t>1.

Proof. The leading ε^-2 coefficients at the four regular nodes are uniquely determined by the four moment equations. Their top row blocks are
  [a_i I,b_i I,0],    a_i=(1−z_i)/5,
  b_i=(z_i^(-1)−z_i)/5, so b_i/a_i=1+z_i^(-1),
and bottom two row blocks are zero. Indeed Fourier inversion for all five nodes gives (1,z_i^(-1))/5 and subtracting the kernel sequence z_i kills the node-0 coefficient without changing moments of powers 0..3. Since a_i≠0 and Q_i has rank at most t, use its top first input block as invertible pivot: write
  Q_i = ε^(-2) [ I; ε G_{2,i}+O(ε²); ε G_{3,i}+O(ε²) ]
                   [ a_i I+O(ε), b_i I+O(ε), ε V_i+O(ε²) ].
This is forced by ordinary rank factorization of the pivot, not an ansatz on the remaining coefficients. Write L for the row3/x block of the ε^-1 coefficient of Q_0, so rank L≤u. Let Z be its top/w block, and W its row3/w constant coefficient block.

Compare negative ε order at row3/x and row3/y in the c,d moments for i≠0 plus node0. For x the equations are Σ z_i² a_i G_{3,i}=−L and Σ z_i³ a_i G_{3,i}=−L. For y, using b_i/a_i=1+1/z_i, there is one more independent constraint Σ z_i a_i G_{3,i} of the form scalar times L: indeed the row3/y ε^-1 node0 block must equal 2L by the equation using z_i³ b_i. The homogeneous solution of the three moment equations is exactly the one-dimensional constant sequence G_{3,i}=G. To see the rank, the 3×4 Vandermonde on z_i,z_i²,z_i³ has rank three; each a_i≠0. The constant sequence solves it since Σ_(i≠0) z_i^k(1−z_i)=0 for k=1,2,3. Hence G_{3,i}=G+γ_i L for scalars γ_i fixed by the nodes.

Next the top/w negative order gives Σ z_i² V_i=Σ z_i³ V_i=−Z. The row3/w constant equations for c and d give, respectively,
  Σ z_i² G_{3,i}V_i + W = I_t,
  Σ z_i³ G_{3,i}V_i + W = 0.
Subtracting cancels both W and the constant G contribution, yielding
  I_t = L · Σ (z_i²-z_i³) γ_i V_i.
This forces rank L=t, hence u≥t. No floating calculation enters.

The hypothesis that the exceptional node is absent at order ε^-2 is real. If it has a low-rank ε^-2 term, leading matrices at the other nodes change by rank-u updates and the pivot/expansion argument must be re-done. Nor does this address other first-factor pencils, higher ε-order schedules, or the full unmasked tensor. It explains why one simple attempt to share almost all of the fifth packet across copies of F722 is dead.
