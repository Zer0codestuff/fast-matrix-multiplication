# Sharp asymptotic vertex density of even-dimensional generalised triangulations

## Statement and scope

Let even d ≥ 2 be fixed. Take n abstract d-simplices, pair every ridge with a distinct ridge by a bijection of its d corners, and suppose the dual multigraph is connected. Self-pairing distinct ridges of the same simplex is permitted. Let v be the number of equivalence classes of corners under the specified identifications. No manifold, face-validity, orientability, or embedding hypothesis is needed.

**Theorem.** For any such pairing,

```
d v ≤ (d−1)n + d(d+1) + 2.
```

In particular the sharp asymptotic supremum of v/n over closed connected generalised d-triangulations is (d−1)/d. If the dual graph has no loops, we also have `2d v ≤ (d+1)n + 2d(d+1)`. The first bound answers Spreer–Tobin's Question 6.9 negatively, even allowing invalid face identifications: no family of connected four-dimensional triangulations can have limiting vertex/facet ratio greater than 3/4. The independence of the argument from face-validity is intentional. The sharp lower construction for the unrestricted class is already in their paper, Theorem 6.4 and Proposition 6.6; our contribution is the matching asymptotic upper and the exact deficit identity below. The statement is not the manifold conjecture 5.1, does not resolve the exact finite optimum or loopless question 6.10, and makes no computational or hardware claim.

## 1. Corner-incidence evenness

Call the global equivalence class of a corner its label. For any label c and any collection U of facets, sum the multiplicity of c on every ridge of U whose paired ridge belongs to a facet outside U. This count is even: each occurrence of c in a facet of U belongs to exactly d ridges, and every internal ridge pairing contributes twice the same multiplicity. This is just an integer incidence count, including loops and repeated corners. No assumptions about the identifications on higher faces are used.

## 2. First appearances and the component bound

Order the n facets so that every facet after the first has some non-loop gluing to an earlier one. Such an order exists by connectedness alone. Let G be the number of facets after the first that contain a label not appearing in any earlier facet. Let B=n−G (including the first facet), and let k be the number of labels in the first facet. Every facet after the first shares d of its d+1 corners with a prior facet under some ridge pairing. Consequently it can introduce at most one label. If it does introduce one, call that label c. It occurs in exactly one corner of that facet, and the only possible earlier ridge is the one omitting that corner. Thus every such introducing facet has exactly one backward gluing, and its distinct forward non-loop gluings all carry c with multiplicity exactly one. In particular v=k+G and k≤d+1.

For facet i write q_i for the number of non-loop gluing arcs to later facets, ℓ_i for the number of loops at it, and t_i for the number of connected components of the induced graph on strictly later facets adjacent to i. Multiplicities are counted in q_i but not in t_i. Always t_i≤q_i. At an introducing facet, apply §1 to any later component touched by i with the fresh label c_i. No arc from this component to a facet earlier than i carries c_i, because that label is absent from every such facet, and no arc leads to another later component. The only possible contributions across its boundary are therefore exactly the arcs to i, each of multiplicity one. Their number must be even. In particular each touched component receives at least two such arcs, and

```
t_i ≤ q_i/2   (introducing i).
```

This also includes q_i=0. Loops do not contribute to any such cut count. There is no assumption of simplicity of the dual graph.

## 3. Exact reverse-component ledger

Reverse the facet order. Adding one node to the graph on later nodes creates one new connected component and merges exactly the t_i old touched components into it (loops make no difference). Starting with zero nodes and ending with a connected graph gives the exact identity

```
Σ_i t_i = n−1.
```

Let L_G=Σ_{introducing i}ℓ_i and L_B=Σ_{other i}ℓ_i. Since the dual is (d+1)-regular with loops counted twice, its number of non-loop arcs is `(d+1)n/2−L_G−L_B`. At every introducing node q_i=d−2ℓ_i. Define the nonnegative integer

```
S = Σ_{introducing i}(q_i/2−t_i) + Σ_{other i}(q_i−t_i).
```

The preceding exact identities imply, literally,

```
S+(n−1) = Σ_i q_i − (1/2)Σ_{introducing i}q_i
         = ((d+1)n−dG)/2−L_B,

dG = (d−1)n + 2 − 2L_B − 2S,

dv = (d−1)n + 2 + dk − 2L_B − 2S.             (1)
```

This holds for **every** connected-prefix facet order, not just a special choice. Dropping nonnegative terms and using k≤d+1 proves the theorem. It also locates the necessary defect of near-maximal pairings: if `dv≥(d−1)n−a`, then for every such order `L_B+S≤(a+2+d(d+1))/2`. In particular asymptotic equality requires sublinear total non-introducing loops and reverse-component slack. At a zero-slack introducing facet every later component touched receives exactly two forward gluing arcs. At a zero-slack non-introducing facet all forward non-loop arcs go to different later components. These are intrinsic count conditions, not a reconstruction procedure.

For completeness a second elementary bound follows by counting backward non-loop arcs. Introducing nodes contribute exactly one apiece; all other nodes contribute at most d+1−2ℓ_i apiece. Hence

```
(d+1)n/2−L_G−L_B ≤ G+(d+1)B−2L_B,

dG ≤ (d+1)n/2 + L_G−L_B.
```

In the loopless case this gives the stated 2d v bound. This additional inequality is not claimed to resolve Question 6.10.

## 4. Sharpness and precise prior comparison

Jonathan Spreer and Lucy Tobin, *Vertex Bounds in Triangulated d-Manifolds and an Application to 4-Manifold Complexity*, arXiv:2401.11152v2 (revised 1 July 2026), official primary text https://arxiv.org/html/2401.11152v2, §6, Theorem 6.4 and Proposition 6.6, construct closed connected triangulations with n=d+2+dk and v=d+2+(d−1)k for every k≥0. Thus the asymptotic ratio (d−1)/d in our unrestricted upper is attained, in every fixed even dimension. A bounded number of their 0–2 vertex moves (described in §2.3) fills the other even facet counts if desired, without changing the limiting ratio. Their stated four-dimensional pseudomanifold instance at k=2 is proven; Remark 6.7 describes the validity of the entire canonical pseudomanifold family as experimental. We do not assert the missing validity classification. The negative answer to Question 6.9 holds independently of it because our upper applies to every (even invalid) face-paired triangulation. Throughout, infinite families are measured with facet count tending to infinity, as in their asymptotic extremal question.

The same primary source gives the general prior v≤n+d (Proposition 3.4), the conditional branching-number bound (Theorem 5.21), and §6.9 asks whether limiting >3/4 can occur. Our unconditional even-dimensional count uses neither topological manifold conditions nor a branching-number hypothesis. Targeted current searches (1 Jan 2027 UTC, direct arXiv, GitHub and current preprint indexes) for the paper title, authors, exact Question 6.9, vertex ratio 3/4 and the dumpling construction returned the July revision and its index copies but no equal-scope answer. Novelty is subject to independent review.

## 5. Exact controls

`verify.py` independently checks literal labeled ridge-incidence fixtures and integer identities without solving a gluing instance, inferring a topological type, or using a numerical search. It includes the two-facet pillow and folded pairs and explicit tree-shaped incidence fixtures for even d up to 16. The incidence components of suffixes in the tree fixtures are supplied by the rooted tree and are checked directly by edge coverage and unique parent incidences. The known lower count arithmetic and all feasible small aggregate ledger parameters are checked separately. For tree fixtures, any quotient labels actually equal under glueings are required to respect the displayed labels; the verifier tests that condition but does not independently certify higher-face validity. The proof of the upper does not depend on these tests. Replay uses only Python's standard library.
