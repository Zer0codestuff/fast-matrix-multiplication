# F684. Beyond separability: arbitrary paired linear maps around independent dense multiply calls

This removes the endpoint-separability assumption in F681. It gives a smaller but strictly super-input-size lower bound for Fibonacci incidence, and a strictly super-input-size lower for Boolean incidence, in a much broader routed model. It is NOT a lower bound for unrestricted bilinear rank, or for dense calls whose shared computation is paid once, or for arbitrarily large linear map norms.

## Leaves with arbitrary routing

A paid leaf independently performs a full dense multiplication a×b×c, preceded by arbitrary linear pullbacks of the physical A and B pair-entry vectors into its two dense input matrices, and followed by arbitrary linear scatter from its dense output to the physical C pair entries. Denote the matrix/entry Euclidean operator norms of these maps by s_A,s_B,s_C; they may be dense nonseparable maps with arbitrary signs/complex phases. A global scalar weight may be absorbed into any map (the norm product is unaffected by moving it around). The overall computation is the sum of all such leaves. Domain/output masks identifying legal original interval variables are built into the three maps. No full ambient PSD identity, independent physical boxes, or independent coordinate subspace embeddings are assumed. Over Q we can interpret the maps and norms over R.

For each physical A entry ik, denote by U_ik the a×b input to the leaf when only that entry is 1; thus U_ik is a column of the linear pullback in matrix form. Similarly V_kj is b×c. For each physical output ij let Z_ij be its scatter dual matrix c×a, with conjugation arranged as needed. Regardless of other leaf coefficients even on invalid chains, on a legal chain (i,k,j) the ABSOLUTE coefficient is ≤ |tr(U_ik V_kj Z_ij)| ≤ ||U_ik||_F ||V_kj||_F ||Z_ij||_F.

For each bank r_A=(||U_ik||_F)_ik, we have ||r_A||∞≤s_A and Σ||U_ik||_F²≤ab·s_A² by the Hilbert–Schmidt bound for the full pullback (rank≤ab). Therefore for v_A≤1/2,
  ||r_A||_{1/v_A} ≤ (ab)^v_A s_A.
Similar for r_B,r_C with bc,ac. This is precisely where nonseparable maps become amenable: their combined column budget is controlled by output dimension, not by a tensor decomposition of the routing.

## Weighted pair-domain norm and price

Use weights w=(1,3/5,7/10,49/50) on the four ascending bit chains. View these now as the nonnegative 3-tensor K(w) with 3 pair-entries per leg, on support (0,0,0),(0,1,1),(1,2,1),(2,2,2), i.e. (A_ik,B_kj,C_ij). Denote its form norm on ℓ^{1/v_A}×ℓ^{1/v_B}×ℓ^{1/v_C} by L. As in F678 the norm tensorizes EXACTLY even though these are paired-entry domains. For each leaf apply this bound to its vectors of the three Frobenius column/row norms. Summing weight over only legal Fibonacci chains restricts the nonnegative Boolean tensor, hence cannot increase the upper bound. We obtain a weighted ABSOLUTE leaf contribution at most
  L^m s_A s_B s_C (ab)^v_A (bc)^v_B (ac)^v_C.

Price choice: u=(5/26,64/169,5/26) is exactly on the F668 dense-dual boundary Σu+2√Πu=1. Choose v_A=v_B=105/338, v_C=84/169, all ≤1/2. Then (v_A+v_C,v_A+v_B,v_B+v_C)=1−u. Consequently the width monomial is bounded by the paid rank of the full dense multiply using the actual rectangular rank exponent equality (V. V. Williams, The exponents for rectangular matrix multiplication are also tight, Theorem 1 and §4.1; rely on that result, not a reproof). Summing leaves and using the target weighted legal coefficients, all equal to 1:
  Σ_leaf (paid scalar products) · s_A s_B s_C ≥ (weighted target mass)/L^m.
In particular, no independently paid full-dense-leaf scheme with subexponential product of the three local linear operator norms can reach the flattening growth base on either interval problem, even with arbitrary *nonseparable* input/output lifts. Applies even with unrestricted cancellation and reuse of linear forms, as long as every dense multiplication is paid separately and the final output is a linear sum of their scatters. If a smaller product is computed by exploiting an incoming matrix subspace instead of implementing the full dense tensor, or nonlinear reuse between leaves, the model no longer applies.

## Exact paired norm certificate (one real variable suffices)

Let p=105/338 and q=169/85=1/(1−v_C). Write the three powered masses in each of the first two ℓ^{1/p} unit vectors as (x,(1−x)u,(1−x)(1−u)) and ((1−y)v,(1−y)(1−v),y). Set A=x^p(1−y)^p, B=(1−x)^p y^p, G=w1 A, H=w2 B. Optimizing C by Holder, the objective's qth power is
  (w0 A)^q v^{pq} + [G(1−v)^p + H u^p]^q + (w3 B)^q(1−u)^{pq}.
By convexity of z^q its middle term is ≤(G+H)^(q−1)[G(1−v)^{pq}+H u^{pq}]. Then optimize u,v independently by Holder with e=1/(1−pq)=34/13. Upper bound becomes
 [ (w0 A)^(qe) + ((G+H)^(q−1)G)^e ]^(1/e)
 + [ (w3 B)^(qe) + ((G+H)^(q−1)H)^e ]^(1/e).
This is monotone in A,B. AM–GM gives A≤z^(2p), B≤(1−z)^(2p) for z=(x+1−y)/2. Thus exact dyadic interval power bounds on z∈[0,1] prove L≤257/250=1.028. Certificate uses 307 nodes and fully integer rational-power comparisons; F684_ARBITRARY_PAIR_ROUTING_EXACT.json SHA 36db7c4808a91b37b33657b7e31b513b6903e35d57922c45aa974feafdf6ab82.

Boolean weight is (sum w)^m, so lower factor is 820/257≈3.19066>3 per bit. Fibonacci weight transfer is [[1,3/5+7/10+49/50],[1,0]], so lower factor is (1+sqrt(253/25))/(2·1.028)≈2.03366>2 per path vertex. These improve the relevant input-dimension growth only within the stated independently paid norm-weighted model. The stronger factors 3.3522 and 2.0864 of F678/F681 depended on physical boxes or separable-axis maps. This is not a conclusion about end-to-end numerical instability, and exponential operator norm products are permitted by plain bilinear rank complexity.
