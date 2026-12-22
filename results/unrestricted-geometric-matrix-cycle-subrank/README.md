# Finite unrestricted geometric subrank stabilization of ordinary matrix cycles

22 December 2026. For the ordinary order-\(L\) trace tensor of
\(q\times q\) matrices, put \(g=(q+1)!\). Its **geometric border
subrank is exactly \(q\)** over every field whenever
\[
           (g-1)^L<g^{L-1}.                                      \tag{1}
\]
In particular \(L\ge g\lceil\log_2 g\rceil\) suffices (and \(L\ge3\)
for a simple cycle). There are no assumptions on local chart
stationarity, allowed coefficients, valuations, rank-one images, or
approximation order. The proof gives a **single integral homogeneous
equation of degree \(q+1\)** that vanishes on all unrestricted
maps of the ordinary cycle, identically in their coefficients, and
takes value \(1\) on the target diagonal tensor of size \(q+1\).
Thus the same equation works in every characteristic.

More generally, on any connected ordinary graph \(\Gamma\) with
at least two vertices and edge widths \(q_e\), let \(r\ge2\),
\(g=r!\), and \(d_e\) be the dimension over \(\mathbb Q\) of the
matrix-coefficient space of the natural leg permutation action of
\(S_r\) on \((\mathbb Q^{q_e})^{\otimes r}\). Then
\[
       \prod_e d_e < g^{|V(\Gamma)|-1}                           \tag{2}
\]
separates the \(r\)-label diagonal by one integral equation of
degree \(r\). In uniform width \(q\) and \(r=q+1\) this gives
\[
       (g-1)^{|E|}<g^{|V|-1}.
\]
It follows that any fixed connected graph topology becomes exactly
subrank \(q\) geometrically once sufficiently subdivided uniformly
at width \(q\). If its cycle excess is
\(\beta=|E|-|V|+1\), it suffices to have
\(|E|\ge\beta g\lceil\log_2 g\rceil\) for \(\beta>0\);
uniform trees already give \(q\) by their bridge cut. The result
gives an explicit upper onset, not the exact stabilization arity
or a scalar multiplication-count record.

## 1. Multiaffine sampling and exact edge-character spaces

Orient every edge arbitrarily. Write \(G=S_r\), and use
composition \((\alpha\gamma)(a)=\alpha(\gamma(a))\).
At a vertex \(v\), the ordinary graph tensor locally uses one
physical basis coordinate for every choice of its incident edge
labels. Thus a local map to \(r\) dimensions is equivalent to
arbitrary coefficients \(A_v(b;\{i_e\}_{e\ni v})\).
For a tensor \(T\) on the \(r\)-dimensional physical modes and
\(\boldsymbol\pi=(\pi_v)_{v\in V}\in G^V\), form the homogeneous
degree-\(r\) samples
\[
 f_T(\boldsymbol\pi)=
       \prod_{a=1}^{r} T\bigl((\pi_v(a))_{v\in V}\bigr).
\]
Simultaneous right multiplication of all \(\pi_v\) merely reorders
the product. For an oriented edge \(e=u\to v\), put
\(h_e=\pi_u\pi_v^{-1}\). The samples are therefore functions on the
set \(\mathcal H\) of these edge tuples: for a connected graph the
fibers of \(\boldsymbol\pi\mapsto(h_e)\) are exactly the simultaneous
right translates. In particular \(|\mathcal H|=g^{|V|-1}\).
Choose one base vertex potential to be identity to get an explicit
bijection.

Let \(U_e(h)\) permute the \(r\) positions in
\(K^{[q_e]^r}\), so \((U_e(h)i)_b=i_{h^{-1}(b)}\).
Expand the \(r\) copies of the ordinary graph contraction, and
reindex the \(r\) edge labels at vertex \(v\) by \(\pi_v\),
so they are indexed by physical output label \(b\) rather than
copy number \(a\). On \(e=u\to v\), the two resulting tuples obey
\(i_{u,e}=U_e(h_e)i_{v,e}\). The new local coefficient tensor is the
fixed product \(\prod_b A_v(b;\{i_{v,e,b}\})\).
Hence every graph sample is a linear combination of products
\[
          \prod_e U_e(h_e)_{i_{u,e},i_{v,e}}.                     \tag{3}
\]
This is an exact polynomial identity in the chart entries.
Conversely any one product (3) is the sample of a coordinate
chart: at each vertex and each output label \(b\), retain just
the unique prescribed tuple of incident indices. This verifies
the entire linear-span identification, not merely an upper bound.

Thus the possible samples span precisely the restriction to
\(\mathcal H\) of the tensor product of the edge matrix-coefficient
spaces \(F_e\). Over \(\mathbb Q\), its dimension is at most
\(\prod_e d_e\). A useful explicit value in characteristic zero
is
\[
          d_e=\sum_{\substack{\lambda\vdash r\\\ell(\lambda)\le q_e}}
                             (f^\lambda)^2 ,
\]
where \(f^\lambda\) denotes the standard-tableau count. This is
the usual Schur–Weyl list of symmetric-group simples in the tensor
power, followed by the dimension of their direct-sum matrix
algebra. An integral \(0/1\) coefficient matrix shows ranks in
positive characteristic are no larger, though we will not need
modular rank equality.

## 2. Transitivity forces a field-independent separating polynomial

The space \(F_e\) is invariant under left and right translations
of its group argument, since it is a matrix-coefficient space.
Consequently the sample span is invariant under all vertex gauges
\(h_e\mapsto k_u h_e k_v^{-1}\). These gauges preserve
\(\mathcal H\) and act transitively on it: replace the old vertex
potentials \(\pi_v\) by \(k_v\pi_v\).
For the unit tensor \(\Delta_r\), the sample is exactly the
indicator \(\delta_{\mathbf1}\) of the all-identity edge tuple.
Indeed every term in its product is nonzero precisely when the
permutations at all vertices agree at that copy, which means they
all agree, and the value is then \(1\).

If (2) holds, the rational sample span is proper. No delta function
can belong to a proper transitive-invariant subspace, since its
orbit would supply the whole coordinate basis. More is true. Let
\(\Lambda\) be the intersection of this rational sample span with
the complete integer lattice \(\mathbb Z^{\mathcal H}\). It is
saturated, proper, and gauge invariant. For every prime \(p\),
its reduction is still a proper invariant subspace of
\(\mathbb F_p^{\mathcal H}\): saturation makes its dimension equal
to the unchanged rank of \(\Lambda\). Hence it still cannot contain
\(\delta_{\mathbf1}\) modulo \(p\).
The class of \(\delta_{\mathbf1}\) in the free abelian quotient
\(\mathbb Z^{\mathcal H}/\Lambda\) is therefore primitive, since it
is not divisible by any prime. Choose an integer linear functional
on that quotient with value \(1\) on the class. Pull it back to
\(\eta:\mathbb Z^{\mathcal H}\to\mathbb Z\).

The polynomial \(P(T)=\eta(f_T)\) has degree \(r\). By (3) it
vanishes on the universal graph contraction over the integer
polynomial ring in its local chart entries, since every vector
(3) is an integral vector of \(\Lambda\). It therefore vanishes
on graph contractions and their Zariski closure over every field.
Its value on \(\Delta_r\) is literally \(1\). This supplies an
unrestricted geometric obstruction including inseparable or
arbitrarily high orders. There is no averaging over \(G\), and no
division by \(r!\).

## 3. Uniform onset and comparison

When \(r=q+1\), every edge word in \([q]^r\) has a repeated
symbol. A matrix coefficient of \(U_e\) is either zero or the
indicator of a right coset of a word stabilizer. Every stabilizer
contains a transposition, so its sign sum vanishes by pairing,
even after reduction in characteristic two. Conversely for each
transposition a word with that single repeated pair and all other
symbols distinct has stabilizer of order two. Thus \(F_e\) contains
all the two-point coset indicators. Multiplying by the sign
character turns these into the differences on the transposition
Cayley graph, whose connectedness yields the complete zero-sum
hyperplane. Therefore \(d_e=g-1\), in fact in every characteristic.
For a cycle the degree \(q+1\) of the separating polynomial is optimal. Indeed the diagonal restriction realizes every weighted diagonal on any set of at most \(q\) labels. A polynomial of degree at most \(q\) that vanishes on every such coordinate diagonal vanishes identically on the full weighted diagonal, since each of its monomials uses at most \(q\) labels. This argument is over the algebraic closure, even for finite base fields.

For a cycle this is (1). For a general uniform graph, writing
\(|V|-1=|E|-\beta\) gives the condition stated above. The simple
integer upper bound follows from
\((1-1/g)^g<1/2\), by the binomial theorem applied to
\((1+1/(g-1))^g\). The restriction achieving \(q\) on a uniform
connected graph keeps local coordinates in which all incident
indices equal the output label. Connectivity forces a single
global label, with coefficient one, over the integers.

Prior search before the direction and re-check here: arXiv, GitHub,
and 2025–26 preprints for geometric finite stabilization, degree
bounds and graph tensor equations. [Chang–Gesmundo–Zuiddam,
arXiv:2604.19872, §2.4](https://arxiv.org/html/2604.19872v1#S2.SS4)
states eventual value \(q\) over \(\mathbb C\), and explicitly
identifies the stabilization onset as unknown there. Their §4 gives finite-length bounds and, in Example 4.7, the stronger special case of a four-cycle at width two over \(\mathbb C\). It does not give a uniform finite stabilization bound as the width varies. We do not claim priority for that
qualitative complex value. This packet adds an explicit finite
all-characteristic bound and a degree-\(q+1\) integral identity
for arbitrary local maps, together with the weighted graph
criterion. The gap between this bound and the quadratic native
coordinate lower examples is left open.

Relevant primary comparisons: [Seynnaeve, Matrix product states,
geometry, and invariant theory](https://timseynnaeve.github.io/misc/MatrixProductStatesInvariantTheory.pdf)
describes trace identities on homogeneous MPS and the use of
symmetric-group invariants; [Gesmundo–Landsberg–Walter,
arXiv:1801.09106](https://arxiv.org/abs/1801.09106) studies
flattenings and quantum max-flow/min-cut; [2025 moment polytope
separation](https://arxiv.org/abs/2503.22633) gives other graph
tensor obstructions; and the [December 2026 Bell-cycle
preprint](https://hexagonmath.org/pdf/2612.05473v1) concerns
four-site probabilistic/operational conversion. None gives the
finite cycle onset or weighted criterion proved here.

## 4. Replay

The exact verifier requires Python 3 and the standard library. It checks the abstract dimension threshold by integer
powers, the edge spaces from literal permutation coefficients over
small finite fields against the Schur–Weyl dimensions through five
copies, and independent word-versus-edge evaluation on triangle,
square, and theta fixtures with arbitrary dense integral chart rows.
It also records the binary \(S_3\) restriction-map ranks for orders
3–6: the order-six strict deficit is a smaller all-chart obstruction
**over characteristic two** at degree three. The ranks at orders
four and five do not say there is a geometric extraction, only that
this degree-three sample method does not separate at those orders.
The unrestricted all-length theorem above rests on the proof, not
finite fixture extrapolation.

    set -e -o pipefail
    shasum -a256 -c SHA256SUMS
    python3 -B verify.py | cmp - verified.json
