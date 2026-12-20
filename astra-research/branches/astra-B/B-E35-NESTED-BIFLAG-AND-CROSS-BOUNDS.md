# Ordered biflags, one-block comparison, and cross-packet rank bounds

## Ordered biflags on every phase

Fix distinct ordinary names V=(v_0,…,v_(m−1)) and a final
free set W of size l, disjoint from V. For any pair v_i,j
with j later or in W, require the signed colour matrix
on v_i→j to have image in u=(1,1), and on j→v_i to
have kernel containing u. Do this in all three phases.
Edges between free names stay unrestricted.

For any oriented triangle touching V, take the earliest
protected name v_i. Matrix multiplication there contracts
its outgoing colour image into its incoming colour kernel.
Thus each cyclic colour trace on three distinct arcs
vanishes, literally coefficientwise. Partition by earliest
v_i: the VWW formula for that portion treats all later
vertices as unrestricted initially, then specializes them.

In the even lift coordinates for a protected vertex the
basis pair is e_i,e_i−e_(d+i), with A and B slots. Mask A on
the row side against both coordinates of every later name,
and in reverse both row coordinates against B on the column
side. Two literal guards on the diagonal at each protected
name remove the ordinary rho and column offsets. This gives
4ml+2m(m−1)+2m holes per leg (optional complete guards
change the geometry).

## Exact tail and uniform upper bound

For earliest name v_i let h=m+l−i−1 be the later-name
count and p=i the earlier-name count. Write a_j=D(v_i,j),
b_j=P(j,v_i), one factor per input implicit. Six repeated
WW receiver pairs from any earlier sector vanish on the
now-flagged arcs: one of each D/P or S/Q factor is zero.
Their additional same-edge ray Y0−Y3 becomes D or P.
The exact tail at this level is therefore

    T_(h,p) = sum_(j≠k) Π(a_j+b_k) + p sum_j[Π a_j+Π b_j].

For A=sum a_j, B=sum b_j, λ=h+p, it also equals

    λ sum_j[Π(a_j+B/λ)+Π(b_j+A/λ)]
      −sum_j Π(a_j+b_j)−Π(A+B)/λ+p[Π A+Π B]/λ².

Expansion by the three independent legs proves it. The price
per name is min(h(h−1)+2h[p>0],3h+1+2[p>0]). For the final
W→W arcs retain the six stock E33 receivers and one product
per arc (weight m). These never charge a stock pair twice.
Each oriented flagged arc already kills three cyclic stock
prototypes, nine products. The even raw upper bound is

    R_even(2d) −16[C(m+l,3)−C(l,3)] −9[m(m−1)+2ml]
        +l(l−1)+sum_i min(h_i(h_i−1)+2h_i[i>0],3h_i+1+2[i>0]).

Independent finite physical d8 m3 l3: 1,757 versus 2,012 with
the identical 54 holes per phase and same global compressor,
both 16,777,216 exact Brent entries plus three noncommuting
blocks. The stronger fixed macro box partition costs 1,558
for this fixture, so the 255-product gain is only against
the matched local chart, not all known ways to realize the
masked tensor. Replay in replay_E35_nested_biflag.py and
16x16x16_m1757_Q_B-E35-NESTED-BIFLAG-NONLOCAL-m3-l3-adapt-certificate.json.

## Uniform tensor lower, only for the cross packet

View T_(h,p) as a symmetric cubic tensor on 2h coordinates
(α,β). For contraction x=(α,β), its same-half diagonals are
diag(λ₀α_i+sum β−β_i), and the analogous β diagonal, where
λ₀=h−1+p. The AB block entries are α_i+β_j for i≠j, zero
otherwise. Set J=11ᵀ. The slice x=(1,1) has parity blocks
X_±=cI±2(J−I), c=2(h−1)+p. This is invertible for p>0.
For p=0 the only common kernel is the line (1,−1), which
can be quotiented out exactly.

For p>0 take a coordinatewise nonzero vector r of zero sum,
y=(r,r), z=(1,−1), and normalize the slices on the right
by X⁻¹. Their commutator is off-parity, with cross block
equivalent by invertible multipliers to

    K=2·1rᵀ+(2h−2)r1ᵀ−2h diag r.

The row 1ᵀ annihilates it. If Kv=0, put μ=rᵀv, ν=1ᵀv.
Then v_i=μ/(h r_i)+(h−1)ν/h and
(2−h)ν=μ(sum_i 1/r_i)/h. For h≥3 the nullity is one.
The full commutator rank is 2h−2, yielding R(T_(h,p))≥3h−1.

For p=0 put r=(1,…,1,2,−h), with h−2 ones, and take
y=(r,r), z=(r,−r). Let P=I−J/h, C=P diag(r) P. The projection
of the cross commutator block onto the two standard components is

    −h/(h−2) C² + (h−2)/(h−1) rrᵀ.

On 1⊥ the matrix C is invertible because s=sum_i 1/r_i is
(h−2)(2h+1)/(2h)≠0. The rank-one update is invertible unless
t/s²=(h²−3h+3)/(h(h−2)²), where t=sum_i 1/r_i². Their
exact difference is (h−3)(h+1)²/[h(h−2)²(2h+1)²], nonzero
for h≥4. The rank of the full commutator on the quotient
is 2h−2, giving R(T_(h,0))≥3h−2. Separate small proofs give
R(T_(3,0))=6 and R(T_(2,0))=2.

Independent exterior-flattening minors improve h=4 unweighted
to 11≤R≤12, h=5 to 15≤R≤16, and yield all-positive-integer
weight lower bounds 9,13,16,19,22,25 for h=3,4,5,6,7,8.
The q=5, wedge order 2 flattening has rank at most six per
rank-one tensor. Its chosen square minor has exact polynomial
determinant in the moment weight. Integer interpolation, exact
factorization, and zero positive integer roots prove bounds for
every indicated weight, not just sampled residues. Code in
audit_E35_nested_cross_uniform_commutator.py and
audit_E35_nested_cross_koszul_uniform_weight.py. Minors in
B-E35-NESTED-CROSS-KOSZUL-UNIFORM-WEIGHT.json.
These commutator and flattening bounds are algebraic, valid also
for border rank, and only concern the cross packet.

## One-block triangular even comparison

The full three-phase thin invariant-line method was already known
in the adjoining odd E35 chart. Its even replay has a single
m×m A→B hole per phase, no diagonal guards, with D+S=P+Q=0
identically. At (d,m)=(15,12), 10,752 vs11,478 on the same
masks and exact compression, both verified at 729,000,000
Brent coefficients plus three dense blocks. The stronger fixed
macro cover is 7,822 at this highly masked fixture and wins.
Certificate 30x30x30_m10752_Q_B-E35-ONEBLOCK-TRIANGULAR-NONLOCAL-m12-adapt-certificate.json.
Variants with just two or one triangular phases have respectively
4 or 6 colour core assignments; the exact repeat ledgers have 10
or 12 new dyads and 5 or 6 old slots. Full rational coefficient
checks in B-E35-ONEBLOCK-PARTIAL-TRIANGULAR-BULK-EXACT.json.
