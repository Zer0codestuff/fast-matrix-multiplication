# F659 · Exact binary local null-group transformations (not a PSPACE theorem)

Work over F₂. Suppress one fixed common factor; each displayed pair (u,v) denotes the rank-one matrix u⊗v on the other legs. A unit elementary flip of two atoms changes `(u,v),(x,y)` to `(u+x,v),(x,y+v)` or its transposed type, provided all displayed atoms remain distinct and nonzero.

## 1. Two flips rotate a null triple with one restored carrier

For x,y independent and z,w independent:
```
Initial null triple: xz, yz, (x+y)z.  Carrier yw.
(yw,(x+y)z) -> (xw,(x+y)(z+w)).
(yz,(x+y)(z+w)) -> (x(z+w),yw).
Final null triple: xz, xw, x(z+w). Carrier exactly restored.
```
All letters are in their designated legs. The local exhaustive scout `F659_F2_NULL_TRIPLE_ROTATION_SCOUT.py` reproduces this minimal two-flip route in 2×2 directly and tests the 3×3 variants.

## 2. Six flips rotate a null quartet with two restored carriers

Take x,y,u independent, z,w,v independent, and d=x+y+u. Keep xz unchanged. Start with null quartet xz,yz,uz,dz and carriers yw,uv. The following algebraic shears change precisely the shown two terms:
```
(yw,dz)       -> ((x+u)w,d(z+w))
(uv,d(z+w))   -> ((x+y)v,d(z+w+v))
(yz,(x+y)v)   -> (y(z+v),xv)
(uz,(x+u)w)   -> (u(z+w),xw)
(y(z+v),d(z+w+v)) -> (yw,(x+u)(z+w+v))
(u(z+w),(x+u)(z+w+v)) -> (uv,x(z+w+v)).
```
Final null quartet xz,xw,xv,x(z+w+v), and both carriers are restored. Pairwise distinctness and absence of zeros follow by independence of the three named coordinates per leg. This rotates the fixed and varying axes of the null group in a real elementary flip graph, not by an arbitrary packet substitution.

## 3. Exact binary fibre transfers with an off-fibre donor

To transfer δ between two same-fibre atoms b⊗u,b⊗v, add a carrier b'⊗δ with b' independent of b, and use
```
(b⊗u,b'⊗δ) -> (b⊗(u+δ),(b'+b)⊗δ)
(b⊗v,(b'+b)⊗δ) -> (b⊗(v+δ),b'⊗δ).
```
This uses tag direction b', not amplitude rescaling (there is no nontrivial scalar amplitude in F₂). For both fibres being valid and different, u+δ=v would imply the whole requested change is a no-op by swapping the two literal old atoms; omit that request. A donor lying in a null triple satisfies the same local computation, since the changed carrier is outside the fibre. The unchanged helper atoms and the outside tape still need rank/tag separation in a larger construction.

A tagged null triple (d1,d2,d1+d2) supplied to an ordinary x yields a strict 1→4 split into four distinct nonzero pieces x_i with sum x, using three transfers:
- transfer x+x1 between x and d1;
- transfer d2+x2 between d2 and the residual d1+x+x1;
- transfer d1+d2+x4 between the remaining tagged residual and d1+d2.
Tags d1,d2 are independent of every ordinary fibre direction. Zero transfers are omitted.

## 4. Conditional dictionary route; remaining gap

**If** a collision-safe portable bank of tagged null triples/quartets is built, the following solves the parity-and-duplicate difficulty of using F₂ instead of generic rational bases.

At a fixed two-factor fibre, any two constant-size lists of distinct nonzero vectors with identical total can be matched via the off-fibre donor primitive: add distinct independent tags t1,…,t_(m−1) to the first m−1 slots through transfers with the last slot; its tag is their sum. Then adjust the ordinary payload of each slot through transfers with the last, and strip tags in reverse. When the last has only t1, it shares that tag with the first but has distinct payload, first from the original list then from the final list; all other intermediate tags are distinct. A two-slot tag stage reduces to the obvious direct transfer. This also supplies 1→2 splits (x plus a null quartet goes to x1,x2 plus a null triple) and reverse, keeping the count.

Use binary coordinate expansions with actual zero bits omitted. In the first expanded leg add independent padding t_i to a basis e_i of the local span and represent every e_i as (e_i+t_i)+t_i, so all emitted basis rays are padded and avoid unchanged old arithmetic outside. To keep proper first-axis remainders outside as well, temporarily express x=(x+γ)+γ with a fresh guard γ. Park the first isolated γ as a uniquely tagged quartet and peel all padded basis parts off the guarded remainder, retaining γ until the final split. Package the last bare γ as its own quartet and replace the two packaged groups (sum zero) by two portable null quartets. The regular depth-first scheme now has no raw first-axis suffix collision. Previously completed earlier contributions have their last (C) axis tagged as described next, hence cannot duplicate a newly emitted raw B/C branch.

As each nonzero coordinate leaf x is first displayed, before processing another potentially identical raw leaf, convert it plus a stock null triple to the uniquely tagged quartet
```
(x+t_i, t_i+u_i, u_i+v_i, v_i)
```
in its last varying-factor leaf fibre, with fresh private tags for each occurrence. The next raw basis leaf no longer coincides with any completed occurrence. For a fixed coordinate triple, reduce each pair of these quartets (sum zero) to two null quartets; an odd singleton gives the one canonical bare atom plus a null triple. This is just binary coefficient addition. The result is the exact canonical dictionary of coordinate **support**, no need for equal nonzero coefficient counts between the packet sides. Free stock counts may differ by type, but total slot count is determined; any two nonnegative solutions of 3a+4b=T connect by replacing 4 null triples with 3 null quartets or vice versa, via the same fixed-fibre transfer lemma on the 12 stock slots. A constant number of dedicated labels per bounded packet suffices.

Hard remaining part: certify two-way positioning of every required binary null triple/quartet between canonical stock zones and arbitrary local guarded fibres, supplying donor directions with no forbidden coincidences and independent paid decoder pivots. A collective 3/4-flip shift of a common coordinate restores a donor because the sum of the variable factors is zero; the donor's other factor must stay outside the active plane, including all partial sums. The two/six-flip rotations show flexibility but do not by themselves establish that every required donor access can be made with the permitted integer/binary physical arms. In particular reserve normalization needs a stock-fibre donor independent of that board, and if a paid rotation carrier shares its B guard with a learner, one must show the temporary retagging route preserves all other required resources. No literal or physical-quotient F₂ PSPACE result is asserted here. No publication.
