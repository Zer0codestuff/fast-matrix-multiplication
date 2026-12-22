# F662 · An affine-fibre incidence graph can simulate any fixed algebraic source graph

**Abstract lemma, not a new MM lower bound.** Let K be a field. Given a fixed K-graph on vectors whose undirected adjacency (including equality on valid vertices) has an existential polynomial description, there is a fixed explicitly constructible system of equations affine in each of two variable banks separately (linear/bilinear equations in total), such that coordinate-bank reachability of certain explicit points is exactly source connectivity. A coordinate-bank edge fixes either entire X-bank or entire Y-bank and allows any change in the other. In particular there is one fixed such system over Q with a fixed target whose coordinate-bank reachability is c.e.-complete, even though its nonempty neighbours in either one-bank fibre are whole affine spaces. This is a potential source gadget for D754's shared-marginal criterion; realizing the whole system as a minimum identity-anchor **unit-mask** tensor chart is a separate open step, not assumed below.

## 1. Two homogeneous copies and opposite guards

By private intermediate wires, write the fixed source relation between valid vectors u,v as existence of w satisfying a conjunction of degree≤2 polynomials in (u,v,w). For example D705's source uses a fixed rational-counter program, equality and forward/reverse disjunction with Boolean selectors, then quadratic gate lowering. Define X-bank=(u,f,U_X,V_X,W_X,b) and Y-bank=(v,g,U_Y,V_Y,W_Y,a), writing Z_X=(U_X,V_X,W_X) and Z_Y likewise. Require
```
f a + b g = 1,
U_Y = g u,
V_X = f v,
g Z_X = f Z_Y.
```
For each source equation P(z)=0, write it as Σ c_ij z_i z_j + Σ b_i z_i + d = 0. Require its two-bank homogeneous version
```
Σ c_ij (Z_X)_i (Z_Y)_j + Σ b_i g (Z_X)_i + d f g = 0.
```
All of these equations are affine in X at fixed Y and affine in Y at fixed X. No equality is enforced between two products belonging to the same bank. If both f,g are nonzero, divide by fg and use the cross-scale tie to get precisely the original source equations with U=u,V=v. If f=0 and g≠0, all of Z_X is zero, so the homogeneous source equations disappear, but the held Y bank forces u=U_Y/g. The other sole-guard case is symmetric. The first equation forbids f=g=0.

## 2. Soundness along all coordinate-bank changes

Decode the source u whenever g≠0, and v whenever f≠0. When both are exposed they are equal or genuinely adjacent. Treat any invalid singly exposed tuple as an isolated dummy source point; both-active equations require validity, so such a dummy cannot become linked to a different source point.

Under a fixed-Y step, if g≠0 both endpoints expose the same u=U_Y/g. If g=0, necessarily f≠0 on both endpoints and their exposed v is the identical raw v in the held bank. Fixed-X changes give the symmetric statement. Thus every path preserves the source component and cannot reach an unrelated valid vertex through invalid temporary states. Quantitatively a path of L such edges gives a source walk of length at most L+1 by selecting the common exposed configuration at adjacent stages and switching across the at-most-one source edge offered by each two-guard chart.

## 3. Constant-hop completeness

Canonical left state L(u) has f=0,g=1, raw u=v, Z_X=0, Z_Y=(u,0,0), a=b=1. The symmetric right state R(v) has f=1,g=0, raw u=v, Z_Y=0, Z_X=(0,v,0), a=b=1.

Given a certified source edge u→v with witness w, use:
1. At fixed X of L(u), set raw Y-data v and set Z_Y=(u,v,w), keeping g=1,a=1. All source equations vanish because f=0.
2. At fixed Y, set f=1, Z_X=(u,v,w), raw u unchanged, and b=0. Both scales are active and the equations hold by the chosen witness.
3. At fixed X, turn g=0 and set Z_Y=0, retaining raw v and a=1. Now only the right guard is active and fixes v.
4. At fixed Y, reset raw u=v and inactive X auxiliary entries to R(v), with f=1,V_X=v,b=1. This is unconstrained on the other inactive X values.

The reversed-role version joins R(u) to L(v); source self-equality joins the two canonical types for the same valid vertex when a type reset is wanted. Thus exact source connectivity is realized with constant overhead. For Q, rational lists and exact equation checking give c.e. membership. D705's single fixed universal register program with a fixed cleared terminal gives the fixed-target lower bound. Each coordinate-bank fibre is affine, so the result cannot be inferred merely from disconnected fibres or hard within-fibre reachability.

## 4. Scope and hard tensor interface

D754 characterizes elementary minimum chart moves by shared X or shared Y, so realizing the above bipartite bilinear system as a faithful minimum identity-anchor chart would remove the reserve from a characteristic-zero source. A generic **affine determinantal encoding alone is insufficient**: even though one can put each bilinear equation in a tail product cell using copies, simultaneous side assignments may require equality across different mask directions. The elementary lift needs actual minimum-rank unit-mask readbacks and legal shared-marginal updates. Uncontrolled mask stars of differing row/column supports or allowing residual wildcard cells can create extra readbacks, while native Boolean masters are blocked by F661 over |K|>2. This lemma makes no claim to solve that interface, or to be a new literature-priority result for bilinear incidence networks. No publication.
