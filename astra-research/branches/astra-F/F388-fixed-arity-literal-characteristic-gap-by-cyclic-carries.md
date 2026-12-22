# F388 — Fixed arity, fully concise literal 0/1, exact factor-n characteristic gap

For each integer \(n\ge2\) and each power of two \(w\ge12n\), there is an explicit **\(2n\)-way** integer CW edge tensor with all its mode dimensions \(w+2\), concise in every characteristic, with identical literal 0/1 entries and exact field-dependent border
\[
             \underline R_K=
             \begin{cases}
               w+2,&\operatorname{char}K=2,\\
               nw+2,&\operatorname{char}K\ne2.
             \end{cases}
\]
Here the statement holds for fixed-residue Laurent-polynomial border and geometric border over each K, including Euclidean border over R. The ratio tends to \(n\) (half the number of modes) as \(w\to\infty\) with n fixed, and the difference grows linearly in w. This is an auxiliary multiway tensor, not a dense MM rank, exponent, or all-tensor maximum claim. For the trilinear analogue, use the separate F387.

### 1. Binary profile types and integer carries

Use \(\mathbb Z/w\) solely to index rows/columns of 0/1 matrices. Type 0 has \(A_0=I_w\). For \(1\le i<n\), let \(A_i\) be the circulant whose row x has support \(x+S_i\), with \(S_i=\{0,n+i,4n+2i\}\). The positive differences in \(S_i\) are \(n+i,3n+i,4n+2i\). All \(3(n-1)\) are distinct across all types (their three enclosing intervals are disjoint); all are \(<6n\le w/2\), so the signed residues are also distinct. Each \(A_i\) is invertible mod 2: it acts by multiplication by the three-term Laurent polynomial of \(S_i\) (or its reversal) in \(\mathbb F_2[X]/((X-1)^w)\), and its value at 1 is 1.

If two rows of nonzero types have two elements in common, their ordered difference occurs in both triples. Uniqueness forces the same type and same ordered pair in the two original triples; a common corresponding element then forces the same translation. Thus across different types, or distinct rows of the same type, the dot products are 0 or 1. At identical nonzero-type rows the dot product is 3. Dot products involving \(A_0\) are also 0 or 1, with no exception.

Use two physical sites of every type, one on the left and one on the right, and choose a generator coordinate for each row of that type. For two distinct sites of types i,j the literal two-generator block is \(A_i A_j^\top\) reduced entrywise to 0/1 modulo two, and every site has its own single-socle corner coefficient one; all remaining entries are zero. Over the integers the block is \(A_i A_j^\top\) except the two sites of any equal nonzero type have block \(A_i A_i^\top-2I_w\). In particular no corrections happen between different types even if placed on the same side.

### 2. Matched field-dependent lower and upper

* In characteristic two all cross pairs are realized by one symmetric moment \(I_w\) with profiles \(A_i\). Hence F383's explicit common-moment tape gives cap \(w+2\) over the given field. Characteristic-two invertibility of each \(A_i\) gives a full generator pairing between any two sites. A separating cut has at least \(w+2\) rank: isolate the \(w\times w\) cross generator block, together with the two anchors indexed by the all-zero tuple and a single socle on each side. The two anchor columns/rows have zero coupling to the generator submatrix and invertible 2-by-2 anti-diagonal part.
* In all other characteristics, take the flattening with all left sites on one side and all right sites on the other. On the generator tuples carrying exactly one generator per side, its block matrix C has \(C_{00}=I_w\), \(C_{i0}=A_i\), \(C_{0j}=A_j^\top\), and \(C_{ij}=A_iA_j^\top-2\delta_{ij}I_w\) for \(i,j>0\). The Schur residual after pivot 0 is exactly \(-2I_{(n-1)w}\). Thus the generator cross rank is \(nw\), irrespective of whether any \(A_i\) is singular in the tested odd characteristic. The same two anchor slots again add rank 2. Conversely delete all w generator directions at one of the two sites of each nonzero type, costing \((n-1)w\). Every remaining pair (including the two type-0 sites) is now the literal ordinary Gram product \(A_i A_j^\top\) with *no* carry. Use the same common moment of rank w, all \(2n\) socle corners and the F383 shared-anchor derivative construction to realize every deleted direction. This gives exactly \(nw+2\) terms over the given field.

The tensor is fully concise also in odd characteristic: the type-0 sites pair by identity. If a direction at a nonzero type were killed against both the type-0 sites and its own twin, then \(x^\top A_i=0\) and \(x^\top(A_i A_i^\top-2I)=0\), forcing x=0. The mode's zero and socle slices give two independent additional coordinates, as can be seen from all-zero complementary tuple and the single-socle tuple in any other mode; they are independent of every generator slice. This excludes a dimension-loss explanation on either side of the rank gap.

### 3. Scope and replay

Compared to F379 this is not a bipartite graph pattern, and binary border \(w+2\) uses the common Gram rather than two independent banks. The combinatorial ingredient is disjoint difference inventories of three-point circulant profiles (not asserted as a new design theorem); the tensor conclusion uses the exact integer carries and the same tuple-aligned cut on the *literal* target. Relative rank increase can reach \(n\) at fixed arity, without letting the characteristic or width-dependent coefficient alphabet change. The ratio \(n\) is the largest possible from that balanced cut at asymptotically minimum binary rank, not a universal bound on other rank witnesses. Reproduce via python3 f388-replay/verify_circulant_CW_literal_gap.py: 15 families, 34,533,376 exact integer carry coefficients, and all 30,000 Laurent coefficients of the complete 4-mode width-eight fixture over F2/F3/F5 (using the distinct small triple {0,1,3}).

