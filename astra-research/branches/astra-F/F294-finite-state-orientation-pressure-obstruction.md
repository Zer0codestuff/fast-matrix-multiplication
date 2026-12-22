# F294 — Positive pressure of any finite-state implementation can be strictly above the optimal tree pressure

**Main separation.** There is an explicit fixed exact rational seed for ordinary \(2\times2\) matrix multiplication, with the physical row/column-flip orientation group, for which:

1. One deterministic infinite orientation tree attains \(C m^L\) at all depths \(L\), where \(m\) is the compulsory mean growth rate. This is F293.
2. **Every deterministic finite-state controller for the same seed** has a worst-output growth rate strictly above \(m\). In fact for each state budget \(q\) there is a uniform positive lower bound on its extra exponent. An orientation controller is a finite set of states, an orientation attached to each state, and a deterministic next state for each current state and child product index. It must not depend on inputs or the output word.

This is an expressive-power separation, not a practical recipe or a claim that the artificial seed is competitive. It uses 17 deliberately redundant rational products and proves no obstruction for the Strassen seed or a different gauge. In particular it does not lower ordinary matrix-multiplication rank or its exponent.

## 1. Finite-state pressure is a finite hidden Markov problem

Use D791 notation: the unnormalized positive coefficient table is \(b[x,t]\) on \(d\) output coordinates \(x\) and \(r\) products \(t\), and \(m=d^{-1}\sum_{x,t} b[x,t]>0\). Set \(a=b/m\). In state \(i\) of the orientation controller let \(g_i\) be the output orientation, and \(f(i,t)\) the successor. For an output letter \(x\) define the nonnegative matrix
\[
 A_x[i,j]=\sum_{t:f(i,t)=j}a[g_i^{-1}x,t].
\]
The mean \(\bar A=d^{-1}\sum_x A_x\) is row-stochastic. Let \(M_L(i)=\max_{w=x_1\cdots x_L}e_i^T A_{x_1}\cdots A_{x_L}{\bf1}\); the original worst weight is \(m^L M_L(i)\). Each row's mean after each step equals one; in particular \(M_{L+1}(i)\ge M_L(i)\). The words at depth \(L\) have probabilities \(d^{-L}e_i^T A_w{\bf1}\) for the corresponding edge-emitting Markov model, whose \(x\)-labelled matrices are \(A_x/d\).

Consider an irreducible closed class and let \(\sigma\) be its positive stationary law. Then the emitted word distribution \(P_L(w)=d^{-L}\sigma A_w{\bf1}\) is stationary. If for some \(k\) its \(k\)-block differs from the uniform law \(U^{\otimes k}\), put \(D_k=D(P_k\Vert U^{\otimes k})>0\). By stationarity and entropy subadditivity over disjoint blocks,
\[
 L\log d-H(P_L)\ge\lfloor L/k\rfloor D_k .
\]
Since entropy is at least negative log maximal atom, \(\max_w\sigma A_w{\bf1}\ge\exp(\lfloor L/k\rfloor D_k)\). For each \(L\) some state of the class attains at least that weight. A root that can reach the class can reach each such state by a connector of bounded length and with a positive product of entries. Taking the longest of the chosen paths and smallest positive connector weight over the finitely many class states, and using monotonicity of the root's maximum to pad lengths, gives
\[
 \liminf_{L\to\infty}M_L(\text{root})^{1/L}\ \ge\ \exp(D_k/k)>1 .
\]
No mixing assumption or initial stationarity at the actual root is needed. Conversely, if the emitted stationary law is iid uniform, then \(\sigma A_w{\bf1}=1\) for each word, and all entries being nonnegative imply \(M_L(i)\le 1/\sigma_i\) within that class, all \(L\).

Thus an exact-rate finite-state realization exists **iff** some finite-state controller has a closed irreducible class emitting iid uniform from its stationary initial law (one may start in that class). This does not claim that transient states feeding only uniform recurrent classes are harmless for some other starting root. For a given rational controller class of size \(q'\), iid uniformity is decided by linear algebra: build the reachable column span of \((A_w{\bf1},1)\) in dimension \(q'+1\), starting with \(({\bf1},1)\) and left-multiplying by \(A_x\oplus1\); test that \((\sigma,-1)\) annihilates it. Words of length \(\le q'\) suffice; in practice keep only Gaussian-elimination pivots. This checks an infinite equality without enumerating states or all long words.

## 2. A separable table forces an entropy obstruction on every finite controller

Suppose \(a[x,t]=s_x\pi_t\), with \(\pi\) a product-index probability law and \(\sum_xs_x=d\). Suppose the available group acts regularly on the output labels and we identify the orientation alphabet with \(d\) elements. Define the channel \(C[x,g]=s_{g^{-1}x}/d\), which is doubly stochastic. Assume \(C\) is invertible and \(H(\pi)<\log d\).

Under the Markov law of §1, draw the product index \(T\) iid with law \(\pi\) at each step. The state transition is exactly \(f(i,T)\), while the emitted letter is drawn independently at this step according to the column indexed by the current orientation. Given a whole orientation word the output is therefore the memoryless channel \(C^{\otimes L}\) applied to that word's law \(Q_L\); this independence holds because the state dynamics use only the iid product indexes, not the emitted letters. Thus \(P_L=C^{\otimes L}Q_L\) (probability columns). If \(P_L\) were uniform for every \(L\), invertibility and preservation of the uniform law would give \(Q_L=U^{\otimes L}\). But \(Q_L\) is the deterministic image of one initial state and \(L-1\) iid product indexes, so for a \(q\)-state controller,
\[
 H(Q_L)\le \log q+(L-1)H(\pi),
\]
which grows at lower rate than \(L\log d\). This contradicts stationarity emitting iid uniform in every reachable closed class. All entropies use natural logs.

**State-uniform quantitative bound.** Put \(\delta=\log d-H(\pi)>0\), \(\kappa=\|C^{-1}\|_{1\to1}\), and \(k=\lceil4(\log q+\log2)/\delta\rceil\). For any class of size \(\le q\), its orientation \(k\)-block entropy deficit is at least \(\delta k-\log q\ge3\delta k/4\). If its distance to uniform in total variation is \(t\), the elementary maximal-coupling bound
\[
 k\log d-H(Q_k)\le t\log(d^k-1)+h_2(t)
\]
follows by conditioning on the mismatch flag and then on the sampled \(Q_k\) word. Since \(h_2(t)\le\log2\le\delta k/4\), \(t\ge\delta/(2\log d)\). Tensoring the inverse channel multiplies its induced 1-norm to \(\kappa^k\), so the output's total variation is at least \(\kappa^{-k}\delta/(2\log d)\). Pinsker's inequality gives \(D_k\ge \delta^2\kappa^{-2k}/(2\log^2d)\). Thus **every** \(q\)-state controller, from any initial state, has
\[
 \liminf_{L\to\infty}\big(m^L M_L(\text{root})\big)^{1/L}
    \ \ge\ m\exp\!\left[\frac{\delta^2\kappa^{-2k}}{2k\log^2d}\right] .
\]
The loss is explicit but not claimed sharp. In particular stationarity or ergodicity of the actual initial state never enters the quantitative bound.

## 3. Exact ordinary 2-by-2 matrix-multiplication seed

Enumerate the four output coordinates by \(\mathbb Z_2^2\); allowed row/column swaps act by translation. Put \(s=(13/10,9/10,9/10,9/10)\). Begin with each of the eight classical scalar products \(A_{ik}B_{kj}\). Replace the output vector \(e_x\) at \(x=(i,j)\) by the sum of two vectors: \(s/(2s_x)\) and the vector with these same magnitudes, positive at \(x\) and negative at every other coordinate. Their sum is exactly \(e_x\). Each input factor is an elementary coordinate form, with Euclidean norm one. The sixteen resulting positive-table columns are \(c_t s\), where \(c_t=1/(2s_x)\) and there are four at each \(x\).

Choose one positive vector of weight \(\alpha=1/(2s_0)=5/13\); split it as \(128s-(128-\alpha)s\) with the same input forms. The seed now has 17 products and remains exact. All positive-table columns are still \(c_t s\). Let \(m=\sum_t c_t\) and \(\pi_t=c_t/m\); this is exactly the normalization of §2. The two large weights are \(128\) and \(128-\alpha\). The other fifteen, totaling \(<9\), have law mass \(\gamma<1/16\). Then
\[
 H(\pi)\le \log2+h_2(\gamma)+\gamma\log8
 \le \log2+(7\log2+1)/16<\log4 .
\]
Here \(h_2(u)\le u(1-\log u)\), increasing over the relevant interval. In particular \(\delta\ge(9\log2-1)/16\ge7/32>0\). Also
\[
 B/m=(13/10)\max_t\pi_t
 \le (13/10)\,128/(256-5/13)<.66<1.
\]
The channel is \(C=(1/10)I+(9/40)J\), where \(J\) is the 4-by-4 all-ones matrix. It has inverse \(10I-(9/4)J\) and \(\kappa=29/2\). The group operations physically permute the two input rows, present output rows, the two second-input columns and the respective output columns, so each oriented seed is exact; it is not an abstract permutation that changes the target. Exact block composition uses the usual ordered products and requires no commutativity of data blocks. F293 applies since \(B<m\) and \(r=17>d=4\), providing one deterministic infinite tree with optimal coefficient growth \(m^L\) up to a constant. No rate comparison against other seeds is intended.

## 4. Replay and prior scope

`f294-replay/check_finite_state_pressure.py` checks all 256 one-level oriented Brent equations of the ordinary rational seed, the inverse channel and its norm, the rational entropy/mass bounds leading to the analytic separation, and exact matching of tape/HMM word weights for four independent small controllers. It also checks the finite-span criterion for an iid-emitting example and for a non-iid class with uniform one-letter marginals. The proof covers arbitrary finite controllers, not just replay samples.

The entropy-rate bound for a deterministic finite-state transducer is classical (Shannon, [A Mathematical Theory of Communication, Theorem 7](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf)); recovery of a hidden binary law from a nonsingular memoryless channel also has standard precedents (e.g. Lemma A2 in [Rate and Nearly-Lossless State over the Gilbert–Elliott Channel](https://www.mdpi.com/1099-4300/27/5/494)). D791/D789 discuss earlier nonuniform Strassen schedules, including [D'Alberto](https://doi.org/10.4236/alamt.2014.41002). The claim here is the exact finite-controller criterion for positive orientation pressure, a quantitative state budget gap, and a physical ordinary-MM fixed-seed separation using F293, not priority for the probability tools. No publication.
