# Deterministic wide selected multiplication on projective-norm tiles

Local research theorem, not an unrestricted matrix rank lower bound. Let c0=log₂(4/3), and fix any 0<β<c0/4≈.103759. Choose a fixed integer T≥3 with 1/(T−1)+4β<c0. For every sufficiently large binary prime power q and for any connected simple coarse bipartite graph of fixed maximum degree Δ, with F≥B^{C_β,T} live coarse edges, B=q^(T−1), replace each coarse vertex by B(q−1) vertices. Replace each coarse edge by an arbitrarily relabeled copy of the bipartite projective-norm graph below. The resulting connected mask has E=F B(B−1)(q−1) selected outputs, and every width w≤B^β has:

* an exact ordered all-ring signed-tape circuit with O(E) arithmetic and at most E+O(E B^(-η)) paired products (η>0 fixed);
* deterministic uniform O(E) Word RAM, including mask and circuit construction, for signed integer inputs of polynomial height;
* physical coordinate-preserving dense-call price Ω_{T,Δ}(E w^(1/T)), with no probability qualifier and for every supplied gauge, **not** the stronger sharp Ω(Ew) random comparator.

This works without any condition that different coarse edges use same physical gauge or periodic sheets. F polynomially large in B suffices; no enormous density-ratio regime is used for enumerating all local rectangles. This is a more explicit, wide-width deterministic result at the cost of a weaker restricted lower bound. It is not a new projective norm graph construction, nor an algorithm for arbitrary physical masks. When the coarse graph is regular of degree Δ, the physical graph is regular of degree Δ(B−1), with arbitrarily many group sizes and an arbitrarily sparse uniform density regime as F grows.

## 1. Complete tape template versus actual norm edges

Let K=F_{q^{T−1}}, tags i,j∈F_q^*, D=q−1. Use norm N:K→F_q. The selected left and right vertices are labeled (a,i) and (x,j), with norm condition

    N(a+x)=ij.

For fixed a≠x (binary characteristic), i↦N(a+x)/i is a permutation of all D nonzero tags, so the local graph is a D-lift with only the projected diagonal deleted. For a=x, N(0)=0, impossible on the physical mask. Complete this key with the identity permutation solely to form one computational template of the full dense B×B base for the signed tape. Never make these B D artificial diagonal pairs requested outputs. In fact x=a is selector type t=0 in any binary coordinates K≅F₂^L, L=log₂ B, and t=0 is bad when the code dimension d>0. Its naive dot products are skipped outright; no fake private subtraction is used. Even a bank entry on that same base pair can be used as an *off-target crossing*, and all D² tag combinations are still charged there. Deleting the artificial outputs does not delete the crossed factors. The Mersenne tag count D=q−1 need not be dyadic; all auxiliary coefficient spaces can be padded by less than a constant factor without adding any actual paired product. Both numeric factors in every bank lookup remain in the specified order over every data ring.

Connectivity is independent of any asymptotic pseudorandom claim. Given left vertices (a,i),(a',i') with a≠a', find x≠a,a' with

    N((a+x)/(a'+x))=i/i'.

The ratio maps its domain bijectively to K^*\{1}, and every fiber of N:K^*→F_q^* has (B−1)/(q−1)>1 elements for T≥3. Select such an x and the resulting common nonzero right tag j. If a=a', connect both vertices via any distinct a'. Every right vertex has B−1 neighbors. Thus the bipartite graph is connected, and it has degree B−1 on both sides. Every relabeled tile stays connected on its whole two groups; gluing along an arbitrary connected coarse graph preserves connectedness and multiplies each coarse vertex's degree by B−1. The count E refers to the actual norm edges, not to the completed guide.

## 2. Deterministic constrained comparator

Use the primary [Alon–Rónyai–Szabó projective norm-graph theorem](https://page.mi.fu-berlin.de/szabo/PDF/projective.pdf), also stated in the later primary [Mészáros–Rónyai–Szabó norm graph study](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf): the graph NG(q,T) with precisely these labels is K_{T,(T−1)!+1}-free. The bipartite tile is its ordinary two-copy version. In binary characteristic no vertex is self-adjacent, since N(a+a)=0≠i², hence a complete bipartite subgraph with nonempty sides would project to disjoint side label sets; the same forbidden-biclique theorem applies. This argument would not automatically hold with loops in odd characteristic. The artificial completed edges are absent from this comparator.

For any local rectangle a×b, by summing t-subsets of the opposite-side neighborhoods, Kővári–Sós–Turán gives

    e(a,b) ≤ (T−1)a + [(T−1)!]^(1/T) b a^(1−1/T).

For clarity, binom(d,T)≥((d−T+1)_+)^T/T!, Jensen on the a degrees and ≤(T−1)! binom(b,T) prove the bound. The graph is symmetric prior to arbitrary vertex relabeling, so both orientations of the bound remain valid. For global blocks, Σ_{(I,J)∈G}a_I≤Δ A and Σ_{(I,J)∈G} b_J a_I^(1−1/T)≤A^(1−1/T) Δ B' for actual rectangle sizes A,B'; no assertion that the entire replacement is K_{T,r}-free is required. Thus orient with A≥B' and obtain e≤C_{T,Δ}(A+B' A^(1−1/T)).

For a dense call with numerical inner width u and physical support A,B', put u'=min(u,w). The necessary charge is ≥max(AB',Au',B'u')=A max(B',u') by flattenings. Per-call useful units ≤u'e(A,B'); their ratio to charge is bounded by

    C_{T,Δ}(1+A^(−1/T) min(B',u'))
    ≤ C_{T,Δ}(1+(u')^(1−1/T)) ≤ C'_{T,Δ} w^(1−1/T).

Indeed min(B',u')≤min(A,u'), whose displayed expression peaks at A=u'. Each actual selected output requires w rank units on its literal left and right lanes even allowing overlapping dense calls, off-mask dense cells, and arbitrary fixed decoding. The total Ew units prove the price Ω(E w^(1/T)). This deliberately uses only charged flattenings, not the strongest known dense rank exponent nor any constrained mixing assumption beyond no cross-physical-vertex input mixing. No lower for unrestricted rank/Word RAM is claimed.

## 3. Arbitrary-ring arithmetic and deterministic setup

Choose η₀>0 with 1/(T−1)+4β+4η₀<c0, and even d=2floor((β+η₀)L) (use a rational constant chosen within the open gap for implementation). Set k=2^d and W=floor(B^β). On the one completed tile the same deterministic weight-enumerator code gives Ψ≤2^(d−c0 L). The leading part is one private or a direct classical product slot per actual edge, and relative surplus (compared even to the slightly larger guide B²D) is bounded by wΨ + D w² Ψ + (w−1)/√k. This is O(B^(-η)) for some η>0 by the strict margins; the actual norm edges differ by only 1/B and artificial private/fallback terms are omitted. Output decoder has n=2L+log₂ D+O(1) rows in logarithmic units (padding only the constant factor, not changing side exponents). Batched over all live coarse edges, take dyadic column groups with log size t=C' L+O(1)≤log₂ F. For larger F split into these batches and pad only a final batch; dummy paired products need not run. The bank deficit is at least (c0−1/(T−1)−4β−2η₀)L−O(1); shared deficit η₀ L−O(1); pregate deficit (1−β)L−O(1). Choose C' large so n²/(n+t) and d²/(n+t) are smaller than half their applicable deficits. All log-aspect parameters then remain in fixed compact sets. The same pinned [Uznański Integral/Uniform thin theorem](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex) evaluates the four fixed linear maps after central coefficient specialization. The numeric algorithm reads and writes E physical-size outputs in O(E) (which includes gathers and per-gate scatters), independent of the order of the supplied template gauges. Norm arithmetic occurs only on label indices, never on a numeric lane from the data ring.

The setup is completely deterministic (there is no test of random rectangle events): choose a monic irreducible degree log₂q polynomial over F₂ by scan, then a monic irreducible degree T−1 over F_q by scan; each test is polynomial time in log B and T is fixed, so at most O(B poly(L)) elementary bit work. Build the B-entry norm table, and tag product/inverse tables with ≤q² entries, by ordinary finite-field arithmetic. Frobenius powers and central integers are stored in the appropriate combinatorial/data representation, respectively. Field/tape generation and one literal coefficient template cost B^{O_{β,T}(1)}, using exact conditional expectation for the binary code. Select the lower bound on F (hence C_β,T) to dominate this setup and the fixed batch requirement. No map depends on numerical inputs. A gauge list, if provided, has size O(FBD)=O(E/B), or canonical gauges are free to choose. Exact bounded-integer computations use the least power-of-two modulus greater than twice the output height bound, all wires reduced modulo it; the final fixed-width centered outputs are exact. No graph certificate exponential in B or huge sheet exponent is required in this deterministic result.

Prior delta: classical norm graphs already have this incidence density and biclique exclusion; the FMM result is the *compatible exact output-linear circuit with leading one* and deterministic exponent width, alongside its valid scoped comparator on those very masks. It reuses the already reported signed tape, coarse transfer, and thin compiler, and does not claim optimal exponent width, absolute priority, a global matrix multiplication breakthrough, or a stronger result than the separate random-cover Ω(Ew) comparator. Output addressing still uses the same local norm edge labels plus per-coarse-edge vertex gauges.
