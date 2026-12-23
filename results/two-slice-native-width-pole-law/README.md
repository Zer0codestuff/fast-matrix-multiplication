# Sharp width at every native Laurent pole cap for matrix pencils

Let \(K\) be a field and let a concise matrix pencil \(M(z)\) have
\(m\) rows, \(n\) columns, and normal rank \(\rho\). Set
\(v=m-\rho,\ w=n-\rho\); these count its tall and wide positive
Kronecker blocks. Zero-sized minimal-index blocks can first be
removed as nonconcise directions. Fix \(H\ge0\). For each closed
point \(f\) of the projective pencil, let \(g_f(H)\) count its
regular primary blocks as follows:

* If \(f\) is not \(K\)-rational, count all of its blocks.
* If \(f\) is \(K\)-rational, count only the blocks of length
  strictly larger than \(H+1\).

Write \(g=\max_f g_f(H)\), or zero if there is no regular part.
The minimum number of native Laurent slots of total pole
at most \(H\), agreeing with \(M\) after reduction, is
\[
\boxed{\rho+\max\left(v,w,
       \left\lceil\frac{v+w+g}{H+1}\right\rceil\right).}
\]
The lower bound holds over every field, the upper over every
infinite field and over finite fields where the slice change and
all the interpolation node choices below exist. Here a slot is a rank-one
tensor over \(K((t))\), and its total pole is the negative of
the sum of the three factor valuations, truncated at zero.
This is first-precision Laurent agreement only.

The result specializes to the known exact pencil rank at
\(H=0\) over infinite fields, and to our previously pinned
regular-pencil law when \(v=w=0\). For that case a single nonsplit
primary type with \(g\) blocks gives width \(\rho+\lceil g/(H+1)\rceil\) if no other type has more counted blocks. At \(H=1\) a lone
singular arm pays off one entire nonsplit or oversized
primary block per type at no extra width. Two opposite arms
can merge for free at pole one, but that pair cannot also
remove a bad block. At higher caps, a lone arm removes \(H\)
such blocks and an opposite pair removes \(H-1\).

## 1. Square padding with an unchanged physical resolvent

Normalize arbitrary slots to obtain, with \(R=K[[t]]\),
\[
 t^H M_t(z)=P\,D(z)\,Q,\qquad
 P\in R^{m\times r},\quad Q\in R^{r\times n}.
\]
Here \(D(z)\) is diagonal of primitive affine linear
polynomials, and \(M_t=M\bmod t\). Concision gives
\(t^H R^m\subset\operatorname{im}P\): the columns of the
two slices of \(M_t\) jointly span \(R^m\), by a unit
minor at \(t=0\), and their \(t^H\) multiples factor
through \(P\). The transpose argument applies to \(Q\).
In particular \(r\ge\max(m,n)\). All nonzero Smith
orders of \(P,Q\) lie in \([0,H]\).

Add \(r-m\) rows and \(r-n\) columns, respectively,
to obtain invertible \(\bar P,\bar Q\).
In a native Smith frame use \(t^H\) times each missing
coordinate covector or vector. Thus all added rows
or columns are divisible by \(t^H\), and both square
matrices have all Smith orders at most \(H\).
Over \(K(z)[[t]]\) the matrix \(D(z)\) is a unit.
The square pencil
\[
 G'=t^{-H}\bar P D(z)\bar Q
\]
is native (including every added entry) and
\(t^H(G')^{-1}\) is native. Its special rank is at
least \(\rho\). Thus its determinant has order at
most \(H(r-\rho)\).

Now multiply the added rows of \(G'\) and the
added columns by \(t\), forming \(G\). Its
specialization is the original pencil padded by zeros.
Set \(s=r-\rho,\ a=r-m,\ b=r-n\). Then
\[
                \operatorname{ord}_t\det G\le Hs+a+b.
\tag{1}
\]
The physical \(n\)-by-\(m\) block of \(G^{-1}\) is
unchanged by the final scalings: they act only on added
columns or rows of the inverse. That physical block,
after multiplication by \(t^H\), therefore comes from
\[
 (t^H\bar Q^{-1})\,D(z)^{-1}\,(t^H\bar P^{-1}).
\tag{2}
\]
Take any finite eigenvalue \(\lambda\), in an algebraic
extension if needed. The coefficient of \(t^j\) in
each inverse diagonal entry has at most a pole of
order \(j+1\) at \(z=\lambda\): expand the inverse
over the constant coefficient. If \(\lambda\) is
nonnative, the constant coefficient is a unit at
\(\lambda\), and there is no pole at any depth.
Consequently the degree-zero coefficient of the
physical block of \(G^{-1}\) has at most a pole of
order \(H+1\) at a native \(\lambda\), and is regular
at a nonnative \(\lambda\). This uses no invertible
slice on the original pencil. Infinity can be tested
by switching the two slice coordinates.

## 2. Compare the physical inverse through the singular corner

Use the local PID \(\mathcal O=K' [z]_{(z-\lambda)}\),
with \(K'\) containing \(\lambda\). Each singular
Kronecker block has a unit maximal minor there.
Native row/column operations over \(\mathcal O\),
acting only on the physical coordinates, turn the
special pencil into \(\operatorname{diag}(A_0(z),0_s)\):
\(A_0\) contains the untouched regular blocks and
the unit-rank portions of the singular blocks.
These operations and their inverses have no
\(z-\lambda\) poles.

Use this row/column basis to write the actual \(G\) as
\[
 G=\begin{pmatrix}A&B\\ C&E\end{pmatrix}.
\]
Over \(K'(z)[[t]]\), \(A\) is invertible, while \(B,C,E\)
are divisible by \(t\). Put \(S=E-CA^{-1}B\), with
Smith orders \(\mu_1,\ldots,\mu_s\ge1\). Their sum
equals the order in (1). The upper left block of
the inverse, all in physical coordinates, is
\[
 (G^{-1})_{11}=A^{-1}+A^{-1}B S^{-1} C A^{-1}.
\]
Taking degree zero in \(t\), the second term becomes
a matrix of rank at most \(\sum_i(\mu_i-1)\) over
\(K'(z)\). Indeed write \(S^{-1}\) as a sum of
\(t^{-\mu_i}\) times an outer product of native
vectors; the factor \(t\) on each side leaves
at most \(\mu_i-1\) outer products in the indicated
coefficient. The bound is zero on an empty corner.
By (1) the total is at most
\[
                  (H+1)(r-\rho)-(v+w).
\tag{3}
\]

Let \(h=H+1\) for a native eigenvalue, and zero otherwise.
By (2), \((z-\lambda)^h A_0(z)^{-1}\) differs from an
\(\mathcal O\)-matrix by a matrix of rank at most (3).
For any rank-\(k\) matrix over the fraction field of a
DVR, the fractional image modulo its native coordinate
lattice requires at most \(k\) generators: take the \(\mathcal O\)-span of the fractional columns,
which is torsion-free of rank at most \(k\), and pass to its image
modulo the native coordinate lattice. On
\((z-\lambda)^h A_0^{-1}\) the fractional-image
generator count is exactly the number of local
elementary divisors of exponent \(>h\), by Smith
form. At a nonsplit point, residue extension
preserves the number of primary blocks at a given
root, even if inseparability multiplies their
lengths. This proves \(g_f(H)\le (3)\) for every \(f\).

## 3. Compile a lone arm or an opposite pair

Over an infinite field, change the slice coordinates
so the regular elementary divisors have finite
nonzero roots (over an algebraic extension). This
change preserves the pole cap. Consider a tall
singular block of size \((a+1)\)-by-\(a\); its
columns are \(e_0,\ldots,e_{a-1}\) in the reference
slice, and \(e_1,\ldots,e_a\) in the second.

For each regular irreducible assigned to the arm,
join its \(b_f\) primary blocks into the cyclic
companion of \(f^{\sum\ell_i}\), in the native
f-adic bands with successive scales
\(1,t^{-1},\ldots,t^{-(b_f-1)}\). Multiplication by
\(X\) has a factor \(t\) on the links across bands
and reduces to the requested primary blocks.
Let \(C_f\) denote multiplication by \(X\) in the
unscaled frame, \(S_f\) the diagonal scaling
above, and \(A_f=S_f^{-1}C_fS_f\).
Choose a cyclic covector \(B_f\) for \(C_f\);
one is the top coefficient functional in the
underlying quotient polynomial basis. Every
nonzero input polynomial can be multiplied to
that degree without reduction. Attach the
observation \(t^{b_f}B_fS_f\) to \(e_a\) in the
second slice; this vanishes at \(t=0\).
All exponents in \(t^{b_f}S_f\) are in \([1,b_f]\).

If the tall block is to be paired with an
\(b\)-by-\((b+1)\) wide block, add a distinct
linear primary of size \(b\), untouched in its
power basis, at some \(\lambda_0\ne0\) not in the
other primary types. Give its observation
\(t^H B_0\). Restrict the other attached types
to \(b_f\le H-1\), reserving precisely the
largest exponent for that primary.

Write \(d\) for the total number of rows of this
tall construction, including all absorbed regular
coordinates and the possible extra size-\(b\)
primary. Choose \(d\) distinct constants \(z_i\)
away from \(0\) and the primary roots. Form the
constant square row frame \(W_0\): row \(i\) on
the tall coordinates is \(1,z_i,\ldots,z_i^a\);
on a companion bank it is
\(z_i^a B_f(z_i I-C_f)^{-1}\).
It is invertible. Before sampling, the companion
entries form a basis for the functions with
numerator of degree below the degree of the
primary denominator: injectivity follows from
cyclicity by expansion at infinity, and dimensions
agree. Modulo polynomials, multiplication by
\(z^a\) is invertible on this space since the
denominator is prime to \(z\). Distinct primary
denominators are coprime. On multiplying by their
product the whole frame spans the polynomials of
degree \(<d\), so evaluation at the chosen nodes
is invertible by Vandermonde.

Multiply the companion columns of \(W_0\) by
their prescribed nonnegative observation scales,
obtaining \(W\). The diagonal \(D=\operatorname{diag}(z_i)\)
satisfies \(W M_1=D W M_0\) on every existing
column, by the resolvent and the singular shift.
The \(d\) slot formula uses \(W^{-1}\) to decode
and \(W M_0\) to read, with scalar forms
\(x+z_i y\). Its pole is at most the largest
observation exponent, at most \(H\). For just
a lone arm the regular primary capacity is \(H\)
per type, and no new slot was needed.

For the pair, append one column with first
slice \(t^H e_a\) and second slice
\(t^H W^{-1}DW e_a\). The first vanishes at
specialization (\(H\ge1\)); the second has support
only in the size-\(b\) primary, because exactly
those coordinates have observation scale \(t^H\).
Its vector \(c\) is cyclic for the primary
companion \(C_0\). Otherwise the sole left
eigenline of that block annihilates \(c\); extended
by zero on other coordinates, it would be a
left eigenvector of \(W_0^{-1} D W_0\) of
eigenvalue \(\lambda_0\). The existing column
identities give this on every column except
\(e_a\); the hypothesis gives it on \(e_a\) too.
But the chosen nodes avoid \(\lambda_0\).
The limit block \(([I,0],[C_0,c])\) therefore
has the asserted wide Kronecker type: its row
rank never drops and its polynomial right kernel
has degree \(b\). No extra slot was used to add the
column. A transposition handles a lone wide arm.

## 4. Finish the packing

There are \(v+w\) arms, one nominal extra
slot each beyond \(\rho\). If the desired excess
\(s\) is smaller than \(v+w\), pair \(v+w-s\)
opposite arms, possible since \(s\ge\max(v,w)\).
This can occur only for \(H\ge1\). The per-type
capacity over all arms is then
\(H(v+w)-(H+1)(v+w-s)\), exactly (3).
Otherwise keep all arms lone and use \(s-v-w\)
additional regular-only buckets of per-type
capacity \(H+1\). The combined capacity is again
(3). Irreducibles can be assigned independently
of each other because their companion banks
combine by a unit CRT or the observation frame.

For a regular-only bucket, use the same f-adic
band encoding with pole at most \(H\), combine
its distinct types by a unit CRT, interpolate the
product of a degree-\(<B\) encoded vector with
\(x+yX\) at \(B+1\) constants, and reduce modulo
the bucket polynomial. This spends one extra
slot. For each of the remaining short split
blocks of size \(a\le H+1\), replace its root
\(\lambda\) by \(a\) nodes
\(\lambda+t c_i\) with distinct constants.
The monic modulus specializes to \((X-\lambda)^a\),
and the Lagrange inverse has pole \(a-1\).
The *total* pole of every slot in every piece is
at most \(H\). These operations prove attainment.

## Prior art boundary

The classical exact endpoint is due to the
Kronecker-based exact-rank literature, including
[Sumi–Miyazaki–Sakata](https://arxiv.org/abs/0808.1167).
[Baragaña–Roca](https://arxiv.org/abs/1912.08540)
classify rank-one pencil perturbations; this
is not a Laurent tensor-slot pole cap.
[Baragaña–Roca's Weyr follow-on](https://arxiv.org/abs/2507.07152)
bounds characteristic changes under rank-one
perturbations over algebraically closed fields.
[Ganesh–Koiran–Oliveira](https://arxiv.org/abs/2608.10179)
study approximation orders with slice hypotheses,
not the arbitrary native fixed-cap width profile.
The current [GitHub exact-rank library](https://github.com/Tewf/tensor-rank-toolkit)
is an exact finite-field comparator and shows why
small-field interpolation cannot be silently assumed.
Fresh 2025–26 arXiv/GitHub/Hexagon queries found
no matching all-pencil pole/width profile.

The exact replay verifies literal slot
coefficients for the new singular observer
construction, both edge-case orientations, and
the paired closure. The arbitrary-tape lower
bound is the resolvent proof above, not a census.

Run `bash replay.sh` (standard-library Python 3). The eight fixtures check 4,240 specialized tensor coefficient positions and 26,112 positions across the complete raw polynomial expansions. The theorem concerns two-slice tensors, not the scalar rank or exponent of ordinary square matrix multiplication.
