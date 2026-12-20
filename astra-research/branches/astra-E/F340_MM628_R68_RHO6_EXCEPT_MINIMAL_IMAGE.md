# A further rank-68 restriction for the high-ρ branch

Characteristic zero. In the 6×2×8 Yang chart with R≤68, previous F339 excludes common kernel dimension≥2. This note excludes ρ=6 unless l=rank L=6. Conditional only; no new global lower number.

Set F_i:U→W0, i=1,...,d=5, with U dimension8, W0=image L of dimension l, and ρ=max rank of linear combinations. The Yang dimension formula gives rank H≤l+20. Using Yang Lemma 13 gives 5ρ+l≤40. Strong normalization gives ρ≥5, l≥ρ, hence ρ≤6. Assume ρ=6.

## Exact Cartan-style skew lower bound

For a generic flag of F_i, put e_i=dim(Σ_{j≤i} im F_j)−dim(Σ_{j<i} im F_j). The e_i are nonincreasing: overlapping sets of i generic maps have image sums of the maximal dimensions, and the sum/intersection inequality gives 2λ_i≥λ_(i−1)+λ_(i+1), λ_i=Σ_{j≤i}e_j. Skew augmentation satisfies
  rank H ≥ Σ_(i=1)^d (d−i)e_i.
Proof: skew arrays supported on first row/column have independent images in the last d−1 rows of F_1(U). Drop row 1 and project the other rows modulo this image. The remaining matrix is exactly the skew augmentation of the projections of F_2,...,F_d. Induct. This argument bounds rank even when the first row has other contributions.

Thus 3e_1+2e_2+e_3−e_5≤20. With e_1=6, monotonicity gives e_2≤1. Possible l are 6,7,10: l=8 would force profile 6,1,1,0,0 giving rank H≥29>28, and l=9 similarly 30>29.

## The l=7 case forces common kernel 2

Let F_1 have rank6, S=im F_1, K=ker F_1 (dim2), and let θ_i be the scalar projection of F_i modulo S. The left annihilator of H in (W0*)^5 has dimension at least 35−27=8, with relations λ_i F_j=λ_j F_i.

If dim span(θ_i)≥2, then the projection of this annihilator to λ_1 is injective: λ_1=0 forces each λ_i=a_i θ where θ spans ann S, and a_i θ_j=a_j θ_i forces all a_i=0. Its dimension would then be ≤7, contradiction. So the nonzero θ_i span one line. The same equations show that the kernel of projection to λ_1 now has dimension exactly one, with a_i proportional to the coefficient vector of the θ_i. Hence the projection is onto W0*. For every λ_1, λ_1 F_i=λ_i F_1 forces λ_1 F_i(K)=0, so F_i(K)=0. Thus common kernel dim2, excluded by F339.

## The l=10 case forces common kernel 2

Now the generic increments have profile 6,1,1,1,1. Modulo S the linear family of projected F_i has max rank1 and image span dimension4, so all members have a common input covector φ: writing them as v_i⊗φ, we have v_1=0 and v_2,...,v_5 independent. For the elementary rank-one-family fact, if two rank-one maps have both independent image lines and independent row covectors, their sum has rank2; with two independent image lines this forces all row covectors proportional.

Each F_i maps K into S: otherwise a 7×7 minor of F_1+t F_i on a domain basis of a rank-6 witness augmented by x∈K with F_i(x)∉S has nonzero linear coefficient. This violates max rank6. Therefore φ vanishes on K. On U'=ker φ (dim7), the restricted family has images in S and max rank5: a generic combination has nonzero v, adding one domain coordinate to the restricted image, so its restricted rank is ≤5; by closedness the same holds everywhere. F_1|U' has rank exactly5.

The quotient H modulo S on each row has rank10: the skew arrays on a single u with φ(u)=1 give scalar 5×5 skew arrays acting on (0,v_2,...,v_5). Their images are independent because a skew array killing this tuple has all columns 2..5 zero and hence is zero. Since rank H≤30, the restricted H' on U' has rank≤20. If the total image of the restricted family had dimension6, the initial Cartan increments 5,1 give rank H'≥20+3=23, contradiction. Therefore its total image is exactly S'=im(F_1|U'), dimension5, and H' has rank20. Its left annihilator in (S'*)^5 has dimension5 and projects injectively onto λ_1 because F_1|U' is onto S'. The projection is thus onto. The same skew equations imply all F_i|U' vanish on ker(F_1|U')=K. Again common kernel dim2 contradicts F339.

The unresolved cases at R=68 are ρ=6,l=6 and ρ=5. To continue, use the additional information from F339 that under every normalized chart the common kernel must have dimension 0 or 1.
