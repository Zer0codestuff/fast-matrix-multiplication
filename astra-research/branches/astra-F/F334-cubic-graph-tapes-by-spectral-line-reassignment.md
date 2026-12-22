# F334 — Cubic minimum-border tapes by distributing the recipient's spectral lines

A different explicit construction from F333's single rich donor. Let the graph be a disjoint union of \(r\) connected cyclic donor cores \(G_1,\ldots,G_r\) and one connected recipient \(G_B\) (no isolated vertices). Each donor has positive circuit surplus \(p_j+1-D_j\ge1\), where \(p_j,D_j\) are its own edges and vertices. Let the recipient have \(p_B\ge1\) edges and suppose \(p_B+1\ge r\). Then the whole graph pencil has a rational tape at its minimum border count \(p+1\), \(p=p_B+\sum p_j\), with error \(O(s)\) and amplitude \(O(s^{-3})\). Its proof does **not** require any donor to have surplus at least \(r\).

If every donor is unicyclic and the recipient is a tree on at least \(r\) vertices, then the whole physical \(D=p+1\) and the graph is disconnected with no isolated vertices. F333 gives the matching cubic lower. Thus the cubic amplitude and actual isolated-product minimax \(u^{1/4}\) are sharp on these families, e.g. two disjoint cycles plus one edge, and any number of disjoint cycles plus a tree with sufficiently many vertices. The same eponymous actual-RNE scope is exact linear maps, continuum/high-precision inputs and ideal native-field product rounding (F327), not a fully rounded SLP or unrestricted MM. For general donor surplus/recipient cycles the new result is a cubic upper only.

## 1. Exact recipient eigencoordinates have one-sided growth

Tree-split the connected recipient if it has cycles (F328): \(r_B=p_B+1\) physical tree vertices in the lift with fixed identity-preserving compression back to \(G_B\). For any edge \(e\) choose integer 0/1 potential \(D_e\) with \([N_*,D_e]=E_e\), using the tree cut, where \(N_*\) is the edge sum in rectangular square-zero form. The rank-\(r_B\) recipient approximation has simultaneous eigenbasis
\[
  S_B=I+s^{-1}N_*,\qquad S_B(sD_e)S_B^{-1}=E_e+s D_e .
\]
For each lifted tree vertex \(\ell\), write its eigenvector \(w_\ell=S_B e_\ell\) and its dual input row \(z_\ell^T=e_\ell^T S_B^{-1}\). If \(\ell\) lies on the upper/output side, \(w_\ell=e_\ell\) and \(z_\ell=O(s^{-1})\) in norm. If it lies on the lower/input side, \(w_\ell=O(s^{-1})\) and \(z_\ell=e_\ell\). The biorthogonal eigenline has edge profile \(\mu_{e,\ell}=s D_e[\ell,\ell]\), uniformly \(O(s)\). No spectral approximation to an arbitrary matrix is needed for this recipe: the tree simultaneously realizes all edge directions exactly apart from its \(s\)-diagonal perturbations.

Assign one distinct eigenline to each donor (possible by assumption). Any unassigned eigenline is computed by its own product \((x+\sum_e\mu_{e,\ell}y_e)(z_\ell^Tv)\) and exact output vector \(w_\ell\); its amplitude is only \(O(s^{-1})\). Unlike a stand-alone connected-forest factorization as in F333, these assigned eigenlines are distributed across **different** donor cores, each with its own quadratic pad that is tailored to which side of that line carries the growth.

## 2. One padded donor, with exact norms after embedding in the recipient

For a fixed donor, use its connected graph exact zero-sum rectangular circuit of \(p_j+1\) terms from F328. Put its assigned eigenline into one spectator coordinate; put the other unused dimensions needed to reach \(p_j+1\) into virtual coordinates that will be projected away. Complete the two complementary fixed dual bases as in the padded F328 construction. Choose the **opposite** type of allocation depending on which eigenvector is large:

* If \(w_\ell=O(s^{-1})\), put the spectator in the rectangular upper/output block. In the fixed basis W multiply that spectator row by \(s^2\), so its contribution to the cross output factor is suppressed.
* If \(z_\ell=O(s^{-1})\), put the spectator in the rectangular lower/input block. Multiply that basis row by \(s^{-2}\), so the corresponding inverse input column is suppressed by \(s^2\).

Put all virtual pads on the same side as the spectator and scale likewise; they are discarded from the actual inputs/outputs. Apply the standard outer rectangular gauge \(\operatorname{diag}(\tau^{-1}I_U,I_V)\) with \(\tau=s^3\). Donor-edge eigenvalues are \(\tau\) times the fixed circuit coefficient patterns. Their leading rectangular active block equals the physical donor edge; first-slice sum of the spectral projectors is the exact identity on the donor + assigned line (after virtual compression). Now embed the actual spectator output coordinate by \(w_\ell\) and its input coordinate by the covector \(z_\ell^T\). These maps can be ill-conditioned, so their effect must be charged before discussing bias or amplitude.

The following table gives uniform factor sizes **after** embedding. Input denotes the right/covector factor and output denotes the column factor, not product order:
\[
\begin{array}{c|c|c}
\text{slot}&\text{output factor size}&\text{input factor size}\\ \hline
\text{active donor U}& O(s^{-3}) & O(s^3)\\
\text{active donor V}& O(1) & O(1)\\
\text{placed spectator (either case)}& O(s^{-2}) & O(s)
\end{array}
\]
Indeed in the output-large case its U-row size is \(\tau^{-1}s^2\cdot O(s^{-1})=O(s^{-2})\), its dual input size is \(\tau s^{-2}\cdot O(1)=O(s)\). In the input-large case its V-row size is \(s^{-2}\cdot O(1)\), its dual input size \(s^2\cdot O(s^{-1})=O(s)\). No general bound is used for a linear map on the whole padded ambient space; these are the factors of the actual retained rank-one projectors.

Multiplying by the donor-edge weight of order \(s^3\), the only block of order 1 is active U←V, exactly the desired circuit edge because both active factors are untouched by spectator completion and scaling. Every spurious block after embedding is \(O(s)\) or smaller by the table; in particular each cross involving one spectator is now \(O(s)\), not amplified silently to order 1. The raw atom score is \(O(s^{-3})\) since all left-variable weights (including the x variable) stay bounded and the largest output and input factors in this table multiply to \(O(s^{-3})\). Constants may depend on the fixed graph.

## 3. Carry the recipient without another product on assigned lines

For each donor replace the shared scalar of its tape by \(x+\sum_e\mu_{e,\ell} y_e\) for the corresponding assigned eigenline. This addition changes only its **identity** profiles, not any donor-edge variable. Because the first-slice rank-one projectors sum to identity on donor and assigned line, even after the ill-conditioned embedding this gives the exact eigen contribution \(\mu_{e,\ell} w_\ell z_\ell^T\) on the recipient, together with a harmless \(O(s)\) scalar identity perturbation on the donor itself. The sum of the eigenline projectors over all donors and standalone recipient lines is exactly identity on the full lifted recipient. Its y-slice from those same projectors is \(S_B(sD_e)S_B^{-1}=E_e+O(s)\). Finish with the fixed tree-split compression if the recipient was lifted. Thus the whole graph has bias \(O(s)\) and amplitude \(O(s^{-3})\). This checks the mechanism even for nonsymmetric recipient stars (no normalization treating both its eigenvectors and duals as bounded).

The number of scalar products is
\[
  \sum_{j=1}^r (p_j+1)+(p_B+1-r)=p+1 .
\]
This is the actual minimum border count: each donor's connected cyclic surplus is positive, which implies total physical dimension \(D\le p+1\) in this construction (the recipient is connected, so \(D_B\le p_B+1\)). The matching RNE/conditioning lower in the stated balanced no-isolate family is F333, not a purported cubic lower for general unbalanced graphs. The split recipient can be larger than necessary: unassigned lines cost only one product each and still satisfy this count. If the recipient has fewer than r available lines this construction as stated does not attain the requested minimum; it does not allocate two different eigenprofiles to the same donor identity.

## Replay and distinctions

Run `python3 f334-replay/check_spectral_reassignment_cubic.py`. It uses exact rational padded-dual formulas and exact recipient tree shears, two scales on five patterns: two cycles + an edge, three cores + a star, four cores + a tree, a five-vertex recipient with unassigned eigenlines, and an unbalanced positive-surplus example. It verifies all 36252 coefficient checks, exact shared identity, O(\(s\)) bias and the cubic amplitude scale bands. Prior settings: [Ganz](https://hexagonmath.org/pdf/2612.04058v1) for general zero-sum circuit dilation, and F328/F333 for graph-specific circuits/merges. This redistributes actual eigenlines, not an informal repartition of a tensor rank count. No publication.
