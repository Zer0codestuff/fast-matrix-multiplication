# E8 multiplication needs eleven native slots over the integers and ten locally

Let \(B\) be the Gram form of the positive even unimodular lattice \(E_8\). The ten-dimensional algebra \(A(B)\) has a unit, an eight-dimensional space of generators, and a top element \(z\). The product of two generators is their \(B\)-pairing times \(z\); the top element annihilates the generators and itself.

The minimum native border width of its multiplication is **11 over \(\mathbf Z\)** and **10 over every \(\mathbf Z_p\), over every nonzero finite quotient \(\mathbf Z/m\mathbf Z\), and over \(\mathbf Q\) and \(\mathbf R\)**. All of these widths have order-two polynomial tapes. Native means that the rank-one coefficients lie in the stated ring, and order two means the tape equals \(t^2\) times the target plus higher powers of \(t\). The integral lower holds at every finite order and for arbitrary slot banks, not only symmetric tapes. The statements apply to every fixed number of inputs at least two.

The lower also gives a general criterion: for a positive definite unimodular integer form \(B\) of rank \(d\ge1\), the native width of \(A(B)\) equals \(d+2\) if and only if \(B\) is integrally isometric to \(I_d\). In that case the minimum order at width \(d+2\) is three.

## 1. Normalization over the integral formal ring

Set \(O=\mathbf Z[[t]]\), \(K=\mathbf Q((t))\). Contract extra inputs at the special unit, obtaining a bilinear tape \(t^u M=\sum_{i=1}^{D} a_i\otimes b_i\otimes c_i\), with \(M(0)=\mu_{A(B)}\). If the tape originally had fewer slots, the unit slice of rank \(D\) would already contradict it. Set \(R=M(-,1)\), \(L=M(1,-)\); both are invertible over \(O\). The factorizations of \(t^uR,t^uL\), after taking determinants, show all three slot banks, and all \(a_i(1),b_i(1)\), are invertible over \(O[1/t]\).

The product \(m(x,y)=M(R^{-1}x,L^{-1}y)\) is split coordinate multiplication after inverting \(t\). Its unit is \(M(1,1)\) and its coordinate idempotents \(p_i=t^{-u}a_i(1)b_i(1)c_i\) satisfy \(t^up_i\in O^D\). Each character \(\chi_i\) lies in \(O\) on the algebra: it belongs to \(O[1/t]\), satisfies the monic characteristic equation of multiplication, and a negative \(t\)-valuation would make the monic leading term the uniquely least-valuation term. The order thus embeds in \(O^D\) by its characters and contains \(t^uO^D\).

Choose an \(O\)-basis \(1,X_1,\ldots,X_d,Z\) specializing to the displayed basis of \(A(B)\), using the exact unit for \(1\). Take the top-coordinate functional \(\lambda\), so \(\lambda(1)=\lambda(X_j)=0,\ \lambda(Z)=1\) identically. Its pairing \(G(x,y)=\lambda(m(x,y))\) is unimodular: at \(t=0\) it is \(B\) plus the hyperbolic unit/top pair. Let \(V\) be the character evaluation matrix of this basis and let \(\lambda_i=\lambda(p_i)\). Then
\[
 \det G = (\det V)^2\prod_i\lambda_i.
\]
Every \(\lambda_i\) belongs to \(O[1/t]\); the determinant of \(V\) is a power of \(t\) times a unit because \(t^uV^{-1}\) is integral. Taking first nonzero \(t\) coefficients in the determinant identity shows that **every** \(\lambda_i\) has integer leading coefficient \(+1\) or \(-1\): the product of those integers is a unit.

## 2. A sum of integer squares from the unique negative character

Give \(K\) its order with \(t\) a positive infinitesimal. The signature of \(G\) in that ordered field is \((d+1,1)\): diagonalize its constant form over \(\mathbf Q\), then eliminate using the lifted nonzero constant diagonal pivots, whose signs do not change. By the character diagonalization there is precisely one negative \(\lambda_i\), at a coordinate denoted \(-\).

For every pair of physical radical lifts,
\[
 G(X_j,X_k)
   =\sum_{i\ne -} \lambda_i\,
         (\chi_i(X_j)-\chi_-(X_j))(\chi_i(X_k)-\chi_-(X_k)).
\]
This is just expansion using \(\lambda(1)=\lambda(X_j)=\lambda(X_k)=0\). For \(j=k\), every nonzero summand is positive with positive leading coefficient. As their sum is regular, every summand is already regular; there can be no cancellation at a negative leading power. Write \(v_t(\lambda_i)=a_i\). For each \(i\) with even \(a_i\), let \(w_{ij}\) be the coefficient at power \(-a_i/2\) of \(\chi_i(X_j)-\chi_-(X_j)\), setting coefficients at negative powers to zero. The diagonal regularity says that all earlier powers vanish. For odd \(a_i\), the two factors together give strictly positive valuation in every product. For even \(a_i\), the constant term of the contribution is \(w_{ij}w_{ik}\), because the leading coefficient of positive \(\lambda_i\) is \(+1\). Hence
\[
 B = W^{\mathsf T}W,\qquad W\text{ an integer matrix}.
\]

The isometric embedding of the unimodular lattice \(B\) in a standard positive integer lattice splits orthogonally over \(\mathbf Z\): its orthogonal projection has integral coefficients because it uses \(B^{-1}\), which is integral. A coordinate unit vector decomposes into two perpendicular integral vectors, so its norm-one projection is either zero or the whole vector. These projections span the embedded lattice; their nonzero members are orthogonal unit coordinate vectors. Thus \(B\cong I_d\). This is an all-order argument, not an obstruction confined to a preferred chart.

For \(I_d\), an order-three tape is explicit. Write all unit, radical and top dual coordinates as \(1^*,v_i^*,z^*\). The \(D\) input evaluations are
\[
 1^*+t v_i^*\ (1\le i\le d),\quad 1^*,\quad
 1^*-t^2\sum_i v_i^*+t^3 z^* .
\]
The output factors on those slots are
\[
 t^2v_i+tz,\quad t^3 1-t^2\sum_i v_i-(1+dt)z,\quad z .
\]
Their contraction through degree three is \(t^3\mu_{A(I_d)}\), also for any fixed number of input parties. Order below three is impossible already modulo 2. One may see it directly with \(X\) a lift of a norm-one radical vector: each character value is in \(t\mathbf F_2[[t]]\), so \(X(X-t)\) evaluates in \(t^3\mathbf F_2[[t]]^D\) while its special residue is nonzero \(z\). The conductor inclusion from §1 would make that residue zero at order at most two.

## 3. E8 local order two, with integral local charts

Let \(H\) be the rank-two integral hyperbolic plane. For \(H^{m-1}\), put \(C=R^{2m}\) with \(m\) positive coordinates \(p_i\) and \(m\) negative coordinates \(q_i\), \(0\le i<m\), and functional \(\lambda\) of weights \(+1,-1\). For \(1\le i<m\), take \(a_i=p_i+q_i,\ b_i=p_i+q_0\) and set \(b_j'=b_j+\sum_{i<j}a_i\). The unit \(\sum(p_i+q_i)\), the \(a_i,b_i'\), and \(p_0\) are a unimodular basis. In \(1^\perp/R1\) the \(a_i,b_i'\) give a hyperbolic basis. Scale their roles by degrees \(0,1,2\), respectively \(1,t,t^2\), in the split algebra. This produces the claimed order-two multiplication tape, with coefficient prefix and its inverse evaluation verified over the integers.

The \(E_8\) Gram matrix has diagonal 2 and \(-1\) on the edges of a three-arm tree with arm lengths \(1,2,4\). It is positive definite with determinant one: eliminate the three positive arm matrices of determinants \(2,3,5\), leaving the positive center \(1/30\). It is even and not isometric to \(I_8\). At odd \(p\) it is hyperbolic modulo \(p\) by rank and determinant. At 2, the quadratic refinement \(q(v)=v^{\mathsf T}Bv/2\bmod2\) has 136 zeros and 120 ones; the binary quadratic count identifies Arf invariant zero. At both types of primes lift a primitive null vector by Hensel (the polar derivative is nonzero), normalize a partner to pairing one, then subtract its norm quadratic value times the null vector. Repeating splits \(H^4\) over \(\mathbf Z_p\). The order-two chart above and coefficient reduction and CRT give every \(\mathbf Z/m\mathbf Z\).

Over \(\mathbf Q,\mathbf R\), diagonalize \(B\) with entries \(c_i\), \(S=\sum c_i\). In \(k^d\times k[X]/((X-a)(X-b))\), give the singleton weights \(c_i\), and on the last factor put \(\lambda(1)=-S,\ \lambda(X)=1\). Choose \(b=-a/(1+aS)\) with \(a\ne0,\ 1+aS\ne0,\ aS\ne-2\). The two extra weights are nonzero and \(\lambda(X^2)=0\). The representatives \(e_i-c_i X\) give the specified diagonal form in the quotient. The same degree scaling produces the order-two tape. The mode width is minimal by the unit slice and the order is minimal by a nonzero product of two radical lifts, or by reducing the local hyperbolic chart to its residue field and using the identical conductor argument.

## 4. An eleven-coordinate lattice of moments

On \(\mathbf Z^{11}\) put weights \((1,1,1,1,1,1,1,1,1,-1,-8)\) in coordinates \(0,\ldots,10\). Write \(e\) for the all-one vector, \(f=e_{10}\), and \(v=e_0+e_1-e_9\). Then \(e\) is characteristic and isotropic, and \(w=8v+3f\) satisfies \(w^2=-8\) and \(e\cdot w=0\). Its divisibility is exactly eight since its pairing coordinates generate \(8\mathbf Z\). Every vector splits integrally into \(w^\perp\) and a multiple of \(w\) by this divisibility. The determinant of the whole signed lattice is \(8\), so \(w^\perp\) is unimodular with signature \((9,1)\). The vector \(e\) is primitive in this complement and has divisibility one there. Therefore
\[
                 (e^\perp\cap w^\perp)/\mathbf Ze
\]
is an even positive unimodular lattice of rank eight. The evenness follows from \(e\) being characteristic, positivity from the signature, and unimodularity from splitting a plane of determinant minus one with a vector pairing one with \(e\). Hence the quotient is \(E_8\). The replay also explicitly recovers a Gram basis for it without invoking the classification of even unimodular lattices.

Choose integral representatives \(X_1,\ldots,X_8\) for that basis and choose \(Z=e_0\). Denote the signed weights by \(\lambda_i\). Then
\[
 \sum_i\lambda_i=0,\quad\sum_i\lambda_i X_{j,i}=0,\quad
 \sum_i\lambda_i Z_i=1,\quad
 \sum_i\lambda_i X_{j,i} X_{k,i}=B_{jk}.
\]

## 5. Literal integer polynomial tape

For each coordinate \(i\), take the linear form \(\ell_i(t)=1^*+t\sum_j X_{j,i}v_j^*+t^2 Z_i z^*\). For the \((m+1)\)-linear scalar top trace of the \(m\)-input product, use eleven terms
\[
                         \sum_i\lambda_i\ell_i(t)^{\otimes(m+1)} .
\]
Degrees zero and one vanish by the first two moment identities, and degree two is exactly the top trace. In fact its only ordered cases are one top coordinate, or two degree-one coordinates with value \(B_{jk}\), in otherwise unit inputs. The top Frobenius pairing of \(A(E_8)\) is unimodular, so undoing the trace pairing in the last leg is an integral change of physical basis. This gives the stated tape for multiplication itself and requires neither root extraction nor coefficient localization. All eleven literal weights are nonzero.

## 6. Prior work and exact replay

The classical facts about (E_8) and its local lattices are not new; see [Elkies on uniqueness](https://abel.math.harvard.edu/~elkies/Misc/E8.pdf) and the [December 2026 discussion of local hyperbolicity](https://hexagonmath.org/pdf/2612.00360v1#page=68). [Bläser–Lysikov](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2016.19) connect geometric tensor degeneration to algebra smoothing. [Flavi–Obcowska–Seynnaeve](https://arxiv.org/abs/2606.23814) treat iterated multiplication and smoothable rank. [Ganesh–Koiran–Oliveira](https://arxiv.org/abs/2608.10179) distinguish leading order from error degree. [Ganz](https://hexagonmath.org/2612.05056v1) treats geometric smoothability of general finite algebras. The result here is the exact integral native width gap for a specified structured multiplication. It does not claim optimal order at width eleven or a result on ordinary square matrix multiplication.

Run `bash replay.sh` to verify the literal integral and local-chart coefficient prefixes, the Gram matrix, and the recovered eleven-slot basis. All inputs to the replay are included.
