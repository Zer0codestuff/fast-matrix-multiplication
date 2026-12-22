# Output-linear circuits for arbitrary bilinear incidence geometries

**Exact transfer of the independent-audited subfield batching lemma.**
Let \(q=2^m\) and fix positive integer dimensions
\(h_L,h_R,h_C\) with \(H=h_L+h_R+h_C\ge2850\).
Let \(A,X,B\) be vector spaces over \(\mathbb F_q\) of those
dimensions and \(\Phi:A\times X\to B\) **any nonzero bilinear map**.
The literal edges are line labels \((a,b)\), point labels \((x,y)\),
and incidences \(y=\Phi(a,x)+b\). There are \(E=q^H\) edges.
With \(w\le q^{1/300}\) the independent-lane masked product has an
exact circuit over every associative unital data ring using
\[
  E\big(1+O(q^{-1/304})\big)\text{ ordered products},
  \qquad O(E)\text{ total scalar operations}.
\]
Fixed integer scalings are unit-cost. Constants may depend on the
fixed dimensions; they do not depend on the particular bilinear map.
No division, setup/bit guarantee, statement for growing H, or
assertion about dense multiplication. This is a geometric transfer
of [the output-linear affine-tile theorem](RR-SUBFIELD-BATCHED-POLYWIDTH.md),
which itself credits branch C's C935 subfield tile idea.
No new small-local rank tape is claimed.

Choose \(a_*\in A,x_*\in X\) so \(c_*=\Phi(a_*,x_*)\ne0\).
Choose representatives \(a_0,x_0,\gamma\) of \(A/\mathbb F_q a_*\),
\(X/\mathbb F_q x_*\), \(B/\mathbb F_q c_*\) respectively.
For each triple, the small template coordinates
\(\alpha,\beta,\xi,\upsilon\in\mathbb F_q\) label
\[
 \begin{split}
 a&=a_0+\alpha a_*, &b&=\gamma+\beta c_*-\Phi(\alpha a_*,x_0),\\
 x&=x_0+\xi x_*, &y&=\gamma+\upsilon c_*+\Phi(a_0,x_0)+\Phi(a_0,\xi x_*).
 \end{split}
\]
The exact residual is
\(y-\Phi(a,x)-b=(\upsilon-\beta-\alpha\xi)c_*\).
Both embeddings are injective in their two local labels, and each
requested output fixes \(a_0,x_0\) and then \(\gamma\) via the
coset of \(b+\Phi(\alpha a_*,x_0)\). Hence the
\(q^{H-3}\) tiles partition the physical edges, and each tile
is precisely the **same** small affine operator, not a dense call
on its physical row and column coordinates. Each row participates
in \(q^{h_R-1}\) tiles and each point in \(q^{h_L-1}\), a harmless
copying inventory: the total data copies scale as \(2q^2 wq^{H-3}\le
2E\). Arbitrary \(\Phi\) may even change with q; the tape and
linear matrices depend only on the small field q and width w.

Use the same signed local tape, with \(q^3\) private products and
\(R_1=O(q^{3-1/304})\) nonprivate products. Input transforms have
inner \(q^2 w\); restricted output transforms have inner \(R_1\).
Batch the same fixed maps over all \(q^{H-3}\) tile columns.
The common outer exponents are \(3,H-3\) in base q and the cutoff
is \(3-9/H\). Since \(H\ge2850\), it exceeds \(3-1/304\)
with strict constant slack, and easily exceeds \(2+1/300\).
The full computation uses the pinned universal asymmetric thin
theorem only for fixed-linear maps, and its paired products stay in
each literal tile. One subtraction per output applies its private
gate. This proves both total bounds. More generally the same
argument compiles any given edge partition into identical small affine
masks, regardless of vertex overlaps, with I columns in the three
fixed map calls and exact E as long as every edge occurs once.

## Genuinely different graph examples

When \(h_L=h_R=h_C=h\) and \(\Phi\) has no zero divisors
(\(\Phi(a,x)\ne0\) for \(a,x\ne0\)), the graph is \(C_4\)-free:
two distinct slopes \(a,a'\) have at most one common abscissa
after equating the ordinates, because
\(x\mapsto\Phi(a-a',x)\) is injective. Equal slopes and unequal
intercepts have none. Such bilinear maps from a finite presemifield
give affine translation planes after adding the vertical lines.

A literal non-Desarguesian example in the same range is
\(h=950\), \(K=\mathbb F_{q^h}\), and
\[
           \Phi(a,x)=a x-c a^q x^{q^2}
\]
with \(c\in K^\times\) of norm to \(\mathbb F_q\) not one
(e.g. a primitive element when \(q>2\)).
The field-norm obstruction to \(\Phi(a,x)=0\) for nonzero
a and x is immediate by taking norms of
\(c=a^{1-q}x^{1-q^2}\). The distinct \(q\)- and \(q^2\)-Frobenius
automorphisms have joint fixed field \(\mathbb F_q\), and the
second alone has fixed field \(\mathbb F_{q^2}\).
[Albert's primary theorem 1](https://msp.org/pjm/1961/11-1/pjm-v11-n1-p01-p.pdf)
therefore distinguishes its isotope's nuclei from those of a
field and proves the associated projective translation plane is
not Desarguesian. To complete full projective incidence, add vertical
affine lines, the points at infinity, and the line at infinity.
Only \(O(Q^2)\) new requested entries occur for \(Q=q^h\);
use direct length-w products there, costing \(O(Q^2 w)\), well
inside the \(O(Q^3 q^{-1/304})\) surplus and total \(O(Q^3)\).
For the completely projective mask the leading variable E is the
actual number of its incidences (not those of the affine chart).
This transfer does not require the projective graph to be isomorphic
to a field plane, nor replace its mask by a union of dense rectangles.

## Replay

The companion finite field fixture checks the twisted \(\Phi\) rule
at \(q=4,Q=64\), all nonzero pairs have nonzero \(\Phi\), all
262,144 physical edges have one and only one affine tile, every
tile exactly one copy of the small mask, and all endpoint copy
multiplicities 16. The audited width-three ordered-product
local tape and fixed linear batching replay in the earlier subfield
theorem are reused verbatim; this is a separate geometry check.
No publication.

