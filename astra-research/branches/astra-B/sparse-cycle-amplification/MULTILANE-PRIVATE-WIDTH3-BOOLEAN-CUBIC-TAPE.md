# Width three: an exact Boolean-cubic tape with cube-root private overhead

## 1. Statement and model

A projected private tape for \(k\) matching positions and three lanes pays
one ordered product of two linear forms at each tape gate. It must reproduce
all equal-position coefficients of the \(k\) separate three-term dot
products; different-position coefficients may be removed by a separately
charged bank of ordered crossings. No assertion here makes that bank free.

Over every associative unital ring with central \(2^{-1}\), there is an exact
such tape with
\[
  r=k+d,\qquad d=\min\{n:\binom{n+1}{3}\ge k\}.
\]
It uses only \(0,\pm1\) entries in pregates, and integers/half-integers in
the output coefficients. The count is exact, with no interpolation limit,
and \(d=(6k)^{1/3}+O(1)\). Over every ring, without inverting 2, the
pair-only variant has \(d=\min\{n:\binom n2\ge k\}\) and all integer
coefficients.

Over fields of characteristic three the cube-root leading constant is
optimal: the independent existing Frobenius feature lower bound is
\(k+d\le\binom{d+2}{3}\). Our construction gives
\(k+d\le\binom{d+1}{3}+d\) at the saturated sizes, so the two inverse bounds
differ by only \(O(1)\) in \(d\) uniformly. Over characteristic two the
pair-only variant is exact optimal for every \(k\), since the same lower
bound at \(p=2\) is \(k+d\le\binom{d+1}{2}\).
These coefficient-field lower bounds concern this projected tape only.

## 2. A downset and one scalar identity

Take binary feature columns \(x(S)\in\{0,1\}^n\) indexed by all singletons,
then selected pairs, then selected triples. Choose a downset with the empty
set omitted: if there are any selected triples, take all pairs, and take as
many triples as needed. Its size is \(r=n+k\); the selected pairs/triples
are the \(k\) positions. At each position \(T\) use two linear forms \(f,g\)
of the column \(x\):
\[
\begin{array}{c|c|c|c}
T&f&g&\alpha\\ \hline
\{a,b\}&x_a&x_b&x_ax_b\\
\{a,b,c\}&x_a-x_b&x_a-x_c&
 x_a-x_ax_b-x_ax_c-x_bx_c+2x_ax_bx_c .
\end{array}
\]
Here \(a<b<c\) for definiteness. On the binary cube in either row, at least
one of \(f=0,g=0,f=g\) holds. The displayed \(\alpha\) equals \(f\) if
\(f=g\), and zero if at least one of them is zero (definitions coincide at
the overlap). In particular
\[
 D_T(x)=\operatorname{diag}(\alpha-f,\alpha-g,\alpha)
\]
has at most one nonzero entry, always \(+1\) or \(-1\) when present. Put
that signed lane of A and the same unsigned lane of B of position \(T\)
into gate \(x\), or omit that position when \(D_T(x)=0\).
The full gate is the product of those two sums, A first and B second.
Its equal-position dyad at \(T\) is exactly \(D_T(x)\).

The nonscalar terms \((-f,-g,0)\) are linear in the features. To decode,
write \(v_z=(m_z(x(S)))_S\) for a nonempty squarefree monomial
\(m_z=\prod_{a\in z}x_a\) indexed by the same downset.
These evaluation rows form a unit triangular inclusion matrix
\(m_z(x(S))=\mathbf1_{z\subset S}\). The \(n\) coordinate rows
\(v_{\{a\}}\), followed by the \(k\) rows \(\alpha_T\), are another
basis: subtract lower-degree rows from each \(\alpha_T\); its leading
monomial has coefficient 1 at pairs and 2 at triples. The triangular
coefficient determinant is \(2^{\#\text{triples}}\).
Take decoder \(W\) dual to the \(\alpha_T\) basis rows and annihilating the
\(n\) linear rows. This gives
\[
 \sum_{S} W_{T,S}D_{T'}(x(S))=\mathbf1_{T=T'} I_3
\]
literally, because the two nonscalar entries are linear. The inverse
basis uses only \(\mathbb Z[1/2]\), and in fact half-integers: the only
nonunit pivot on any individual row-to-input scaling is one 2, before
the integer inclusion inversion. No manipulation interchanges ordered A
and B factors. Pair-only needs no nonunit pivot.

For an explicit decoder, for a nonempty face \(T\) write
\(b_{T,S}=(-1)^{|T|-|S|}\mathbf1_{S\subset T}\).
The triple decoder is \(b_T/2\). The pair decoder is
\(b_T+\frac12\sum_{U\supset T,\ |U|=3}b_U\), over the selected triples.
Indeed the raw pair difference has an unwanted minus sign on every
incident triple output, so the second term cancels all of those. In
particular, pair output support need not be confined to its own subfaces.
One can first subtract crossings at each gate, compute all inclusion
differences with constant work per face (each has at most seven
nonempty subfaces), and route the triple values to their three pairs.
The whole decoder after crossing subtraction costs \(O(r)\) linear
operations. This does not account for the crossing subtraction itself.

## 3. Small cases and scope

The canonical \(n=3\) odd witness is the seven-point non-Fano configuration
of features. In the alternate display choose f,g as (y,z), (x,z), (x,y),
(x-y,x-z) for the centers e1,e2,e3,e123, respectively; the coefficient
determinant is \(-2\). This is a geometric sharpness witness for the
separately independently audited all-field upper ceiling \(k\le4\) at
fixed excess 3. The Boolean-cubic family itself is not a global affine
mask or general graph-mask algorithm: although any crossing is an ordered
raw-lane product, its reuse count and routing must be proved separately.
In particular, changing the matching positions to optimize the count is
not allowed without re-establishing the literal crossing keys.

## 4. Replay

Run python3 private_width3_boolean_cubic_tape_replay.py from this directory.
The checker derives the decoder by integer subset inclusion and compares
every desired projected coefficient over Q on uneven/full graded downsets.
It then executes the ordered raw-crossing subtraction and decoder in
matrix rings (including odd composite moduli), with a separate even-modulus
pair-only witness. The independent all-field \(d=3\) positive witness
file is PRIVATE-WIDTH3-EXCESS3-NONFANO-UNIVERSAL-ODD-WITNESS.json.

### Further bounds on the scope

Putting \(d_0=\min\{d:k+d\le\binom{d+2}{3}\}\), the exact width-three excess
over \(\mathbb F_3\) is either \(d_0\) or \(d_0+1\): the lower is
Frobenius, and the construction at \(d_0+1\) covers
\(\binom{d_0+2}{3}\ge k\). This is an additive-one statement, not only
asymptotic agreement. The all-field geometric ceiling settles one of
these windows (\(d=3\)): \(k\le4\), with \(k=4\) if 2 is invertible.
Separately, every nonzero linear relation on feature columns must have
support size at least \(w\). A relation with \(s<w\) terms yields a scalar
multiple of \(I_w\) from a combination of at most \(s\) dyads, so it
annihilates every scalar-routing row as well, contradicting invertibility
of the combined coefficient matrix. This is a minimum-distance rule on
the feature code, not a sharp general lower bound.
