# Weighted crown centred algebra and a seven-product gluing obstruction

This is a statement about one six-variable weighted crown packet,
not a bound on a full matrix multiplication witness.

## Exact 7-product centred component

For l=3 let x,y be the two means and write a_i=x+u_i,
b_i=y+v_i. The standard-label variables sum to zero. Set
λ=p+2, and use the quadratic algebras with generators

    ω²−ω+1=0,
    η²+(λ−1)η+1=0.

Let τ_H(1)=0, τ_H(ω)=−1; and τ_G(1)=λ, τ_G(η)=−1.
The centred trilinear form is τ_H⊗τ_G(XYZ) in the
tensor-product algebra A, where in each phase
X=u_0+ωu_1+ηv_0+ωηv_1. Indeed
τ_H((a+ωb)³)=−3ab(a+b), the cubic for three standard
coordinates, and τ_G((a+ηb)³)=λ(a³+b³)−3ab(a+b).
Their tensor product is exactly the centred coefficients.

With α=2ω−1, β=2η+λ−1, D=(p−1)(p+3), the
primitive element θ=α+β has defining polynomial
(t²+3−D)²+12D. Its first four powers form a basis.
Seven distinct rational evaluation points recover a degree-six
product of the two degree-three coefficient polynomials,
then reduce and apply the third-leg trace. The elementary
verifier construct_crown3_centered_field_seven.py exports all
factors and checks all 64 coefficients for nine weights; see
B-E35-CROWN3-CENTERED-FIELD-SEVEN.json.

For p>1 the β discriminant is a positive nonsquare integer
(as D=(p+1)²−4). The two quadratic fields are distinct since
one is real and the other imaginary; their tensor product is
a field of degree four. Its multiplicative rank is at least
seven by the elementary division-field argument: annihilate
three linearly independent first input factors in a nonzero
a; multiplication by a still has full matrix rank four, so
four products must survive. Thus the centred rank is exactly
seven for p>1. For p=1 the same explicit seven-product
upper holds with β²=0; no further lower is needed here.

## No gluing of all mean slices into the standard interpolation

In the two first physical variables, the mean pencil Qx,Qy
is the tensor product of the label norm bilinear form with
colour matrices [λ,−1;−1,2] and [2,−1;−1,λ].
Any pair from a monogenic seven-point product circuit has
an evaluation pair span; the mean matrices in the basis
a,aθ,aθ²,aθ³ and b,bθ,bθ²,bθ³ must be Hankel (entries
depend only on the sum of indices). Here a,b may be arbitrary
units in A, allowing elementary algebra isotopies of the
evaluation products.

The difference QΔ=Qx−Qy is the α-norm trace composed with
a nondegenerate colour functional φ, where φ(1)=p and
φ(β)=p(p+1). Its adjoint of multiplication by s is
multiplication by α-conjugate s̄. If both pairs are
symmetric as Hankel matrices, s=a/b must be self-adjoint
for both QΔ and Qy. Hence s is in the colour algebra.
But Qy's β-multiplication is non-self-adjoint: its β²
defect is 12. Thus s is rational and the two cyclic
vectors can be taken equal up to a nonzero constant.

For p>1, pass to the two real colour embeddings β=±√D.
Then each α copy is complex, and φ has opposite-signed
weights p/2[1±(p+1)/√D] on those embeddings. Write
θ±=x±+iy± and unit a± in the two copies. Primitivity
requires y±≠0 and distinct conjugacy pairs. The Hankel
differences (0,2)−(1,1), (0,3)−(1,2), (1,3)−(2,2)
for QΔ are proportional to the two weighted sums of
|a±|²y±² times respectively 1, x±, |θ±|². The first
difference balances two nonzero weights; the next two
then force x+=x− and |θ+|²=|θ−|². Their unordered
complex conjugacy pairs become identical, contradicting
primitivity. The argument allows arbitrary common unit.

At p=1 work in complex dual numbers. Write θ=X+iY with
X=x+cβ, Y=y+dβ. Primitivity requires y≠0. The first
difference makes φ(wY²)=0 for the norm unit w; the next
then forces c=0 because φ(β)≠0 and wY² has nonzero
constant. The third difference similarly forces d=0,
again contradicting primitivity. So neither the field
nor its dual-number specialization can absorb both
mixed slices this way.

The other two legs of the centred multiplication circuit
also become evaluations after a unit: reduce the
Lagrange polynomial via its quotient by (θ−t_i), and
use τ₀=coefficient of θ³ with the divided difference of
the defining quartic. In this basis τ₀ of that divided
difference times z is z(t_i). Thus no pair in a seven-point
monogenic centred circuit can absorb its full mean slice.
Any extra rank-one term that vanishes on the fully centred
subtensor repairs at most one mean leg; retaining these
seven terms therefore requires at least three new terms to
cover all mixed slices. This does not exclude rank ten or
other rank-seven centred circuits or other gauges.
