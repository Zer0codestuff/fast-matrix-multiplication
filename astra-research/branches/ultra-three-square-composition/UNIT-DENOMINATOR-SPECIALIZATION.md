# Simultaneously making primitive affine denominators units

Let `l_i(T)=a_iT+b_i` be finitely many primitive affine integer polynomials: gcd(a_i,b_i)=1. There is a nonzero commutative finite-free Z-algebra A with an element t such that all `l_i(t)` are units. Conversely a nonprimitive affine denominator can never become a unit in any nonzero finite-free Z-algebra. In particular any **single fixed finite** formal bilinear kernel valid over the localization of Z[T] at such factors has an exact integer simulation after specializing T into a constant-size coefficient algebra. A formal identity with a denominator 2 alone is not covered.

Constant denominators in the primitive class are ±1 and can be dropped. Delete duplicate projective roots, allowing an overall sign, and let `P_i=(-b_i,a_i)` be the primitive integer coordinate pair of each finite root. Also include `P_0=(1,0)` for the monicity constraint. For each i>0 choose an integral homogeneous linear form `U_i(X,Y)` with `U_i(P_i)=1`, by Bézout. Let `Q_i(X,Y)=Y · prod_(j>0,j≠i)(a_jX+b_jY)`: it vanishes at all other prescribed projective points, and the integer `m_i=Q_i(P_i)` is nonzero. Put `M=lcm_i |m_i|`.

Choose an integer lambda sufficiently large and divisible by phi(p^k) for every p^k dividing M, and with `2 lambda >= deg Q_i`. If z is divisible by p then z^lambda is 0 mod p^k; otherwise it is 1. Thus the homogeneous degree-`D=2 lambda` polynomial `H=X^(2 lambda)+Y^(2 lambda)−(XY)^lambda` equals 1 mod M at every P_i: for each prime at least one coordinate of P_i is a unit. Also H(P_0)=1 exactly. Correct independently with

`G(X,Y) = H(X,Y) + sum_(i>0) ((1-H(P_i))/m_i) Q_i(X,Y) U_i(X,Y)^(D-deg Q_i).`

This is integral and homogeneous, and equals exactly 1 at every prescribed point. In particular f(T)=G(T,1) is monic of degree D. For each i, its resultant with l_i is ±`a_i^D f(-b_i/a_i)=1` up to sign. The Sylvester matrix has determinant ±1, so a Bézout identity in Z[T] makes the class of l_i a unit in A=Z[T]/f. A is free of rank D with basis 1,t,...,t^(D−1).

After a univariate rational family is proved as a formal identity, this construction gives a clean integer descent when every denominator is a product of primitive affine factors. The extension need not be a field. In a base unital ring, all extension generators are central, so computing each auxiliary coefficient requires at most D² ordered products of base-ring elements. For a fixed finite kernel or fixed finite recursion menu, D is a uniform constant for the entire schedule, not a per-level exponent penalty. The degree produced here can be enormous, so this is not a practical crossover claim. No claim is made for arbitrary polynomials, unrestricted rational constants, or rational formulas valid only at one special parameter.

The nonprimitive obstruction follows because l_i(t) is a multiple of an integer a with |a|>1. Its multiplication matrix on the free abelian module A has determinant divisible by a, so it cannot be a unit.
