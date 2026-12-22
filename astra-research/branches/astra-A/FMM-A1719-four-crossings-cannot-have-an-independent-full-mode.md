# A1719 — At four crossing products, no full marginal can have dimension four

Scope: same six unresolved rank-24–25 exact characteristic-zero glues as A1713/A1716. Any width≤24 requiring exactly four crossing products must have their four factor columns linearly dependent in **every** mode. In fact no full marginal can have dimension one either (shared full factor), so the remaining profiles have dimensions in {2,3} in each mode. This is not a rank-25 theorem.

Suppose four crossing products sum to the mixed-free tensor X, with C factors independent. A/B opposite-color blocks vanish slotwise, because contraction on C can isolate each slot. Each original paired factor therefore belongs wholly to the S pair space, wholly to the E pair space, or is an arrow with a mixed factor in A and B=b, or a mixed factor in B and A=a. In particular every product that lies in a genuine crossing must use at least one A/C or B/C opposite-color pair. We analyze the arrow orientations.

## At most one mixed-only orientation

Assume all mixed arrows have B=b (the other case is symmetric; no mixed arrows also satisfies this assumption). Let D be the span of the four paired dyads, D_S^0 and D_E^0 the spans of the purely S and purely E original dyads and U the span of the mixed arrows. For each of the pure S/E spans, start its basis with the kernel of projection B modulo b, and complete with original pure dyads. Every kernel vector is a dyad with B=b, so the resulting basis consists of dyads. Write V_S and V_E for the respective complementary spans from this construction, and let U' be the sum of the two kernels and U. By projection B modulo b,
```
D = V_S ⊕ V_E ⊕ U'.
```
Indeed the projected B factors on the two sides are in disjoint subspaces, and projection is injective on the two complements. All of U' is in the single arrow space B=b, so choose any dyad basis there. A pure S vector in D has zero V_E component by projecting modulo b, and a pure E vector has zero V_S component.

Re-express X in this basis. Contractions on C by pure exclusive S covectors have paired output in the pure S space because all mixed blocks vanish. Likewise for exclusive E covectors. Consequently the coefficients of the V_S basis on C are wholly S, and those of V_E wholly E. The remaining U' products share B=b and are mixed-free in aggregate after subtracting the pure products. This gives a partition of the remaining crossing terms as in A1716, closing the case. The four C factors being independent ensures D has dimension four (otherwise the width could already be lowered by a paired dependence); this reasoning never increases that width.

## Both mixed-only orientations

For an ordered opposite pair, its active-slot set is empty or has at least two slots. If there are exactly two, their full factors on the third axis are proportional. A mixed-only A slot crosses through A/C only; a mixed-only B slot through B/C only. If all slots are mixed-only, opposite pair cancellations separate by orientation. If three slots are mixed-only, the unambiguous slot must partner the unique slot in its orientation, acquiring the same shared full ray of the third mode. Then again the two cancellations separate by disjoint pairs. If there is exactly one mixed-only slot in each orientation and an active edge involving it has size two, its unambiguous partner must share the corresponding full A- or B-shared ray. The opposite orientation is then forced to partner the other unambiguous slot. The active edges partition into the two independently canceling pairs. All these cases are A1716.

Thus in the connected case one mixed-only slot occurs in each orientation and the other two slots are unambiguous. Each opposite pair involving one of the mixed-only slots must involve both unambiguous slots. The two unambiguous slots then have the same pure side on both A and B, with nonzero exclusive components in both. Call it D (dominant side, S or E); the opposite side is O. Each mixed-only slot has C factor entirely on O, with nonzero exclusive component: a C component in D would give an uncanceled opposite color with the unique O factor in its mixed A or B leg. The unambiguous slots must have O-exclusive C components as well.

Gauge the mixed-only terms as (A_0 b C_0) and (a B_1 C_1), and the unambiguous terms as (A_2 B_2 C_2,A_3B_3C_3) with A/B in D. Project the A/C mixed edge to D-exclusive A and O-exclusive C. Only terms 0,2,3 occur, all nonzero. Their full B vectors have rank exactly two: a dependence exists, and a D-exclusive B vector is not proportional to b. Their column nullity one then forces the paired projected products to be proportional, so the O-exclusive C components of 0,2,3 are proportional. To verify the nullity argument, every scalar evaluation of the paired factors yields a 3-vector in the one-dimensional kernel, all coordinates of whose relation are nonzero. Hence all paired factors are nonzero multiples of a common dyad. The B/C edge gives the analogous proportionality for 1,2,3. Write
```
C0 = w,   C1 = γ1 w+s l,
C2 = γ2 w+f2,   C3 = γ3 w+f3,      f2,f3 on the D side.
```
Here choose the lift w=C0 in O_C; C1 lies in O_C and has the same exclusive ray, so s is scalar and nonzero (C full independence). The other gammas are also nonzero.

The coefficient of w in X is pure O in A/B, since the nonzero O-exclusive component of w forces mixed-free projection on all D-exclusive components in the other two axes. As no input A/B pair has two O-exclusive components, this coefficient is just
(A_{0,O}' b+\gamma_1 a B_{1,O}), with its shared scalar absorbed into (A_{0,O}'). Splitting (B_1=B_{1,O}+B_{1,D}) after this regrouping gives the exact identity
```
X = A0,O' b C0 + a B1,O C1
      + A2 B2 f2 + A3 B3 f3 + s a B1,D l .
```
A1718 checks the three remaining support orbits (up to axis and side symmetries) and expands this regrouping independently in rational symbolic gauges. No exact rank proof relies on just sampling those gauges.

## Rank budget for the connected case

If D=E, the first two displayed terms give X_S as two pure S products. Adding any scalar multiple of the shared cube to X_S keeps rank≤2: since l lies in span(C0,C1), absorb its two components into the A factor of the first shared-b term and the B factor of the second shared-a term. X_E is two arbitrary pure E products plus a one-leg shift. By A1711 the pure E subtotal therefore has rank at least (4-2=2), even allowing the pre-existing u bridges and scalar ambiguity. On S we need t+u≥21−2=19. With the four crossings, width≥19+2+4=25.

If D=S, the S part consists of the two pure S terms plus (s a B_{1,S} l), which absorbs any scalar cube by adjustment of B on its shared line. Hence t+u≥21−3=18. The two E terms have either A=a or B=b, so projecting E modulo a and b kills them both and kills all one-leg shifts. The quotient has rank 3 (A1716/A1717), giving e≥3. Total width≥18+3+4=25 here also. This contradicts a width≤24 formula.

The next possible case is an inseparable crossing buffer of four products with every full count in {2,3}; more crossing products remain possible. No bound of 153 for arbitrary six-square multiplication follows.

Independent A1718 symbolic and support replay SHA-256 `d732bccd7aff78e1a0ab9fb1b6eba560b3afc30dae29a354ec5dea400588aefe`.
