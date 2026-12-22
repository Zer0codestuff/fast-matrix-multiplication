# The sharp odd-phase window for pairwise RNE: the 4/3 unstable scaling

Continuation of PURE-PAIRWISE-SUBCRITICAL-COMPLETE-PHASE-DIAGRAM.md (a38349b5…). Fix one positive Gaussian entrance spread s. Fix an odd phase c, and let the continuous mean phase of that entrance be c+δ (our chart translates c to 0). At j further ordinary ties-to-even doublings, put θ=4/3. There is a finite **strictly positive** scalar Λ depending on the fixed entrance scale, such that as δ→0 and j→∞:

- if δ θ^j→u∈R, the output centered count tends to the ternary law with probabilities
  \[
     p_0=1/3+z(\Lambda u),\qquad p_\pm=(2/3-z(\Lambda u)\pm D(\Lambda u))/2;
  \]
- if δ θ^j→±∞, the output tends to point mass at ±1.

The universal trajectory V(u)=(z(u),D(u)) does not otherwise depend on s:
\[
  G(z,D)=(3z^2/2-D^2/2,\ (4/3+z)D),\qquad
  V(u)=\lim_{k\to\infty}G^{k}(0,\theta^{-k}u).
\]
In particular zero gives the uniform ternary law, and the width exponent of the shrinking phase window is \(\log_2(4/3)=.415037…\). The quantizer itself is never changed. This is a comparator limit with a matching direct physical three-word example below; it does not assert a uniform finite-H two-factor Gaussian entrance rate at the shrinking phase scale.

## 1. Quantitative local flow with off-ternary words retained

Use the odd-centered Q in the previous note. Write P_j for the law at phase δ>0, P_j^- for its point reflection (the entrance at phase −δ), and Δ_j=P_j−P_j^-. Reflection commutes with the count chart and P_j≥st P_j^- at all stages. Define D_j=P_j([1,∞))−P_j^-([1,∞)), z_j=P_j(0)−1/3, d(x)=(|x|−1)_+, p_j=P_j(d>0), and B_j=Σ_x d(x)^2 |Δ_j(x)|. Advance the fixed entrance a constant number of levels to put its symmetric law in the small tail basin and z_0 near zero, then for all tiny |δ| by W1 do the same. We count j from that fixed level until §3, and absorb its offset into Λ at the end.

Let q=8/9. With just one tail parent d(Q)≤(2/3)d(tail parent); with two tail parents d(Q)^2≤2(d(x)^2+d(y)^2). The L¹ basin supplies a uniform bound on Σp_j, hence

    E_{P_j} d² ≤ C q^j,  p_j≤C q^j.

Here the initial second moments are uniformly finite in a phase neighborhood. This follows by the same centered norm inequality as in the phase diagram or the tilt proof below. Constants and thresholds may depend on the fixed entrance scale, not on δ or j.

The signed law satisfies Δ' = Q_*(Δ⊗(P+P^-)). The signed tail norm then obeys

    B_(j+1) ≤ (q+Cq^j) B_j + C q^j D_j.                 (1)

For x outside and y inside, directly charge the factor 2·(2/3)^2=q to B_j. If both are outside, use 2(d(x)^2+d(y)^2) and the tail mass/second moment of P+P^-; since d≥1 there, the unweighted tail Δ is ≤B_j. For x inside and y outside, the same bounds charge C·E d² (D_j+B_j), because Δ(0)=0 and |Δ(1)|=|Δ(−1)|≤D_j+B_j. This covers all ordered cases and gives (1).

The one-sided gap inequality from the phase diagram gives D_(j+1)≥(1−p_j)D_j; D_0>0. Thus D_i≤C D_j for i≤j, with uniform C. In §2 we show B_0=O(δ), D_0≥c₁δ. Iterating (1) now yields

    B_j ≤ C(j+1) q^j D_j.

Use any fixed ρ∈(q,1) to absorb (j+1) q^j. For the D update, use the reflected convolution formula: terms y=0,1 contribute (1+P(0)−p)D, y=−1 involves D_2 bounded by B, and y outside the ternary set costs O(p(D+B)). The zero update comes from x+y=0 exactly. Comparing central masses using |P(1)−P(−1)−D|≤p gives

    D_(j+1)=(θ+z_j+ε_j)D_j,    |ε_j|≤Cρ^j,
    z_(j+1)=(3z_j²−D_j²)/2+O(q^j).                   (2)

The coefficients are literal even when the tail contains asymmetric large values. A bound on the unsigned tail alone would not justify an error proportional to D_j in the first equation.

Choose a fixed small b>0 and let J(δ) first have D_j≥b. Choose the fixed advancement at the start large enough that on the symmetric trajectory z_0 and the tail second moment are very small, then shrink the neighborhood of δ. For j<J, induction in the second equation of (2) keeps |z_j| small; the exact lower bound D'≥(1+P(0)−p)D then gives ≥(6/5)D. More precisely, contracting the small |z| term using 3z²/2≤κ|z| with κ<ρ, and using D_i≤C D_j for past i, yields

    |z_j|≤C(ρ^j+D_j²),   Σ_{i≤j} D_i²≤C D_j²         (j≤J).

All factor logarithms of D'/D are defined and bounded below; near j=∞ before exit, z and ε are small. Consequently D_j is within fixed positive factors of δ θ^j up to the exit, using Σ(ρ^j+D_j²)≤C. For small δ, J→∞ by finite-stage continuity and the exit value is ≤2b using (2) in the late small neighborhood.

## 2. Linear response and the strictly positive renormalized constant

Start finite Gaussian comparator depth m with n=2^m independent normals at means c±δ and common variance s² n (use the uncompensated exact recipe; the independent parity tokens have unchanged law). Relative to center c, Gaussian likelihood ratios are

    L_δ = exp[δ(\bar G−c)/s²−δ²/(2s²)].

The unquantized \bar G−c is Gaussian of variance s², exactly and uniformly in m. Hence derivatives of any bounded output probability in δ are uniformly bounded on compact intervals to all fixed orders. For instance the second derivative of an event is E[1_event L''_δ], ≤C/s² uniformly in δ by evaluating the score under the shifted mean. By compactness for derivatives and pointwise comparator convergence, the limiting fixed-entrance probabilities are differentiable, with the same second derivative bound (or take the joint macro limit and apply the tilt directly). This applies to every fixed subsequent stage as well by viewing it as a new spread.

The weighted signed total variation at the fixed initial stage is O_s(|δ|) with weight 1+d². To see the required Cauchy bound, in the unshifted symmetric finite-start process decompose the output into the exact normal sample mean, average initial parity-rounding errors, and a sum of level averages of bounded addition-rounding errors. Means of all errors are zero by reflection; within each level the terms are independent and uniform bounded. For a level with M nodes its average has L⁴≤C/√M by the elementary fourth moment formula; Σ_{M=1,2,… dyadic} M^−1/2 is finite. Thus centered output L⁴ is bounded uniformly in m. Now sup_{|f(x)|≤1+d(x)^2} |E[f(K)(L_δ−L_−δ)]|≤C_s |δ| by Cauchy and the explicit likelihood ratio. Passing first finite subsets to the limit proves B_0=O(|δ|), and the same method with one likelihood and E K⁴ controls the shifted second moment. This does not claim analytic variation in an unbounded total variation norm without the displayed moment check.

For strict **linear** response, ascend to a fixed broad ancestor s′≫1. At phase c+1 the compensated Gaussian comparison gives D≥C/s′−O(s′^−3) >0 (same threshold argument as in phase diagram §3); at c, D=0. The just-proved second-derivative bound for the difference of the two tail events is O(s′^−2). The mean-value theorem therefore gives D'(c)>0 at sufficiently broad fixed s′. Lower bound (2) of the phase-diagram note propagates that positive derivative to our starting stage, since central mass at the broad stage is positive and persists on the finite descent. Thus a := lim_{δ↓0} D_0/δ exists and is positive. Each later finite-level D_j also has positive derivative at δ=0, so in (2) the quotients defining ε_j have continuous extensions to δ=0, with the same O(ρ^j) envelope.

For the symmetric trajectory z_j(0)=O(ρ^j). Thus the convergent product

    Λ = a ∏_{i≥0} [1+(z_i(0)+ε_i(0))/θ] > 0             (3)

exists at the advanced entrance. Every factor is positive by the exact derivative inequality, and the tail logarithms are absolutely summable. Up to times before the small exit, divide the corresponding finite product for positive δ by (3), take logs, and first fix an early prefix. Its log converges to the symmetric log prefix; the remaining difference is bounded by the summed O(ρ^i) tails plus O(ΣD_i²). Therefore:
- whenever δ θ^j→0, D_j ~ Λδθ^j;
- whenever δ θ^j stays small positive, the log ratio has limiting error O((δθ^j)^2), in the limsup sense for sequences. Here j is before J when the allowed bound is sufficiently small, by the already established two-sided constant-factor estimate at J.

This gives both the scale and its normalization, not merely a formal derivative at one stationary law.

## 3. Global matched scaling

Near (0,0), G is Lipschitz with a constant L<θ² in the max norm (its derivative is diag(0,θ) at the origin). For small u>0 the pure ternary orbit starting at (0,θ^−k u) has −D²≤z≤0, 0<D≤u at every intermediate step: the first inequality is invariant for small D by the formula for G, while D′≤θD. The same holds for u<0 by reflection. Consecutive starts with one step applied differ by O(u²θ^−2k); telescope after propagation by L^k. This proves V(u) exists uniformly for small u and depends continuously on u. It satisfies V(θu)=G(V(u)), hence extends to any finite u by finitely many exact G iterations. Those are valid probabilities on the ternary simplex; the limit and extension are closed under G.

To transfer the actual noisy-tail flow when δθ^j→u small, cut off the last K steps. For fixed K and j→∞, (3) and its quantified comparison give

    D_(j−K)=Λu θ^−K+O(u³θ^−3K)+o(1),    |z_(j−K)|≤C u² θ^−2K+o(1).

In that window p and B vanish, so (2) converges over the retained K steps to the exact G evolution, with perturbation of initial z,D. Its propagated error costs at most C L^K u² θ^−2K→0. For finite larger u first remove a fixed number of final steps to reduce to the small-u case and then use the functional identity. For u=0 this gives the symmetric fixed point; for negative u use reflection. Removing the fixed advancement made in §1 replaces Λ by its product times θ to the negative number of advanced levels.

If δ θ^j→∞, the exit estimates imply j−J(δ)→∞, while exit tail goes uniformly to zero. The compact ternary slice D∈[b,2b] has uniform δ_{+1} attraction under G: D′=D(1+P(0))≥D, hence ΣP(0)<∞ and the zero equation forces the two outer masses not both positive, so D→1. Monotonicity in iteration number and continuity give uniform convergence on that slice by compactness (Dini). Fixed-step continuity of the original map in W1 transfers a finite common run from near that slice into the strict even-attractor basin (1732a566… §1); the W1 error of deleting the exit tail is o(1) by its squared-distance bound. This proves escape to δ_{+1} when the remaining number of levels diverges. No estimation of a two-factor physical entrance at δ depending on H has been used.

## 4. A literal physical shrinking-phase family

Take the same single-flat-binade example as in the phase diagram, now with centered stored words −1,0,+1 at probabilities 1/3−δ/2,1/3,1/3+δ/2, and first factor 1. Its chain is **exactly** G from (0,δ), at every precision with the three adjacent words and intermediate exponents available. Therefore the same scaling theorem holds with Λ=1 in actual RNE when the width is 2^j. All operations stay at their one precision; the exact dot's mean count δ→0 and its variance O(2^−j) imply its correctly rounded word is the central odd word with probability→1. On the other hand the computed word's limiting probabilities follow the sharp crossover. The finite-width physical example uses varying operand probabilities, not externally randomized roundoff.

The scaling is about the incoming *mean phase* perturbation and a symmetric reference law, not an arbitrary small deformation of every input tape. No finite-width speed or rank change; a quantitative two-factor transfer would need uniform control on the symmetry-breaking error before the flat stage, beyond the existing fixed-ratio W1 entrance.
