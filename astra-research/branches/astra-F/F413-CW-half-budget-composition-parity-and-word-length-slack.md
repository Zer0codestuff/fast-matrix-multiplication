# F413 — Composition parity at the half-budget boundary, and quantitative short-word slack

Let \(T_A\) be a weighted graph CW tensor via F411, with N total generator directions and alternating forms \(\Omega_i\). Suppose a scalar linear combination J of these forms is nondegenerate over the chosen field K. Hence N is even and every common isotropic subspace has dimension at most \(N/2\), so the border rank is at least \(N/2+2\). Put \(T_i=J^{-1}\Omega_i\), and let \(\mathcal A\subseteq\operatorname{End}(V)\) be the unital algebra they generate, with involution \(a\mapsto a^\dagger=J^{-1}a^\top J\). A submodule of maximum isotropic dimension among the invariant ones is denoted by its dimension \(\beta\). This need not equal the maximum over **all** common isotropic subspaces of the forms.

**Exact boundary:** \(N/2+2\) is attained iff there is an \(\mathcal A\)-invariant Lagrangian, because on a J-Lagrangian L the condition \(\Omega_i(L,L)=0\) is equivalent to \(T_iL\subseteq L^\perp=L\). Over an algebraically closed K the criterion is exactly that **each self-dual simple composition factor type of V occurs with even multiplicity**. No absolute novelty for the underlying category-theoretic dévissage: see [Quebbemann, Scharlau and Schulte, Quadratic and Hermitian Forms in Additive and Abelian Categories](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/quebbemann2.pdf) and [equivariant characteristic-two treatment by Nebe and Parker](https://doi.org/10.1112/blms.12748) for related Witt reductions. The formulation is a new application to the CW half-budget and an elementary proof for alternating forms in the present model.

**Slack:** if words of length ≤2h span \(\mathcal A\) and \(a_h\) is the dimension of their **length≤h** subspace (including the identity), then for every field
\[
       \underline R_K^{\rm split}(T_A)
          \ \ge\ N/2+2+\left\lceil\frac{N/2-\beta}{2a_h-1}\right\rceil.  \tag{1}
\]
For geometric and real Euclidean ranks use the respective field. This supplies a quantitative separation, not just failure at equality, when an alternating module has a large anisotropic remainder but short spanning words.

## 1. Parity criterion and exact invariant isotropic dimension

The module dual \(S^\vee=\operatorname{Hom}_K(S,K)\) has action \((a\lambda)(s)=\lambda(a^\dagger s)\), contravariant and exact. For any invariant isotropic L, the two outside graded pieces of \(0\subseteq L\subseteq L^\perp\subseteq V\) are L and \(L^\vee\) under J. Thus the quotient \(L^\perp/L\) must retain at least one copy of each self-dual simple type S of odd multiplicity in V. Denote the sum of those simple dimensions by \(\Delta\); it follows that \(\dim L\le(N-\Delta)/2\).

Take an invariant isotropic submodule L of maximal dimension, and pass to \(L^\perp/L\). Any nonzero invariant isotropic subspace of the quotient would lift to a larger one, so there is none. For a simple submodule S in this quotient, restriction of J has invariant radical; since S is not isotropic, the restriction is nondegenerate. Orthogonally split S off, leaving an invariant nondegenerate complement, and repeat to decompose the quotient as an orthogonal sum of nondegenerate simple alternating modules. Every one is self-dual. Two isomorphic ones S,S' have their alternating forms proportional after an intertwining identification \(\phi:S\to S'\) by Schur (endomorphism division ring K over the algebraic closure). If \(J(\phi s,\phi t)=c\,J(s,t)\), choose \(\lambda^2 c=-1\); the graph \(\{s+\lambda\phi(s)\}\) would then be a nonzero invariant isotropic submodule, impossible. This graph construction works in characteristic two without dividing by 2. Hence only one of each simple type remains, and parity shows exactly the types summed in \(\Delta\). We get
\[
                      \beta=(N-\Delta)/2
\]
over algebraically closed fields. Self-dual simple types carrying only a symmetric nonalternating form cannot occur with odd multiplicity here: the quotient would have to contain such a type with a nondegenerate alternating form, a contradiction. This is a parity assertion about the actual module factors, not eigenvalue multiplicities of any chosen operator.

## 2. Short-word slack proof over any field

For L commonly isotropic of dimension \(d=N/2-\delta\), put \(L_j=\{x\in L:Wx\in L \text{ for every word W of length}\le j\}\). If \(x\in L_{j-1}\), each word W of length j lands in \(L^\perp\): the suffix acts into L, and \(T_i L\subset L^\perp\) by hypothesis. Normalize a nested linear basis of word subspaces, extending length≤j−1 by words of length j. Only the new basis words impose additional constraints, rank≤2δ each on \(L_{j-1}\) via \(L^\perp/L\). Thus \(\dim L_h\ge d-2\delta(a_h-1)\).

For x,y∈L_h and any word W of length at most 2h, split W into two factors each of length≤h, and use that each \(T_i^\dagger=T_i\) so the involution reverses words. Then \(J(x,Wy)=0\) as both shifted arguments lie in L. The spanning hypothesis gives \(J(x,ay)=0\) for all a∈\(\mathcal A\). Consequently the full \(\mathcal A\)-span of \(L_h\) is isotropic: \(J(ax,by)=J(x,a^\dagger b y)=0\). Therefore \(\dim L_h\le\beta\); rearranging gives (1). Ordinary reference powers not assumed multiplicative. The words are in one normalized pencil, not arbitrary Kraus or noise maps.

## 3. Multiplicity forms and existing examples

Replace blocks by \(A_{ij}\otimes Q\) for one nondegenerate symmetric multiplicity form Q of dimension k. The normalizing form and generators are \(J\otimes Q\) and \(T_i\otimes I_k\), so the same word spans apply. When \(\mathcal A=M_N(K)\), invariant subspaces are exactly \(V\otimes W\) for multiplicity subspaces W (use matrix units), and \(\beta=N\,\mathrm{wi}(Q)\) where \(\mathrm{wi}\) is the maximal dimension of a totally bilinear-isotropic subspace. Thus anisotropic multiplicity over a formally real field, or more generally arbitrary chosen Q with small Witt index, forces linear slack from (1) if the anisotropic dimension grows linearly. Over an algebraic closure with k even, there is always a k/2-plane totally bilinear-isotropic for Q (split alternating or diagonalized symmetric; char2 diagonal unit pairs are isotropic), giving exact \(Nk/2+2\). For the literal F412 using Q=I_k, this recovers the quantitative real bound from old lopsided algebra data and, for **odd** k, the geometric lower \(15k+3\) (the unique alternating simple of dimension 30 occurs an odd number of times). It is not a classification of the next geometric border value for odd k.

The novel scope is the combination with the physical CW identity and quantitative finite word-span bound; no new Witt-group theorem, exact ordinary/asymptotic lower, or MM rank is claimed. No dissemination.

