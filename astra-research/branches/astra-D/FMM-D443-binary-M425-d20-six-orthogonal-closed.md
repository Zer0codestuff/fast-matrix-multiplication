# The d20 profile with six orthogonals and ten highs is impossible

Consider the unique canonical profile (16 compatible, 6 orthogonal, 0 mixed, 10 high), D=ell=8,q=k=4. D441 forces the same literal 2D ghost palette G in all three colors after physical enlargement. D442 forces G to be matched on two independent A and B rays, hence its only rank-one tags are g_j=a_j⊗β_j, j=1,2. The ten high diagonals must form a basis modulo L'=L⊕G. We show that at most nine distinct suitable rectangles are available, without enumeration.

## Global projected low menus on the two-dimensional A quotient

Project A by A_G=span(a_1,a_2). Denote the three nonzero quotient A rays by r_0,r_1,r_2=r_0+r_1, with old low basis occupancies (2,3,3) by D442. For each r_i let B_i be the span of the B factors of its old basis group, and B_{c,i} the span of that group's old basis factors in physical palette c. The two five-factor active contraction bases of D442 show
  dim B_0=2, dim B_1=dim B_2=3,
  B_0⊕B_1=B_0⊕B_2=V.
The six-factor active group spans V, so B_1+B_2=V and B_1∩B_2=<w> for one nonzero w. In particular every old B group is independent, its decomposition across the physical lanes is direct, and the triple intersection is zero. It follows that the eight projected rank-one old atoms are independent: a relation among the three projected A groups would require the same B sum in all three groups. Thus the kernel of A-projection on L' is exactly G.

For any physical palette c, its projected rank-one menu at fixed A ray r_i consists of the nonzero vectors in
  D_{c,0}=B_{c,0}+(B_{c,1}∩B_{c,2}),  D_{c,1}=B_{c,1},  D_{c,2}=B_{c,2}.
Indeed a combination in the three A groups gives coefficient pair (p_0+p_2,p_1+p_2) with p_i∈B_{c,i}; for a prescribed pure row set the other combination to zero. There is at most one exceptional lane t with w in both B_{t,1} and B_{t,2}, by directness in each B group across lanes. Only this lane can use an extra r_0 vector p+w with p∈B_{t,0}.

For fixed projected A colors (including zero) and fixed distinct nonzero B rays b_0,b_1,b_2 of a rectangle, the three actual A factors are unique if they exist. In fact compare two lifts. In each lane their A difference times its fixed B ray is in G, so if nonzero the B ray must be β_1 or β_2 and the difference the corresponding a_j. The three B rays are pairwise distinct. Hence there are at most two nonzero A differences, and if there are two they are the independent a_1,a_2. Their sum cannot be zero unless all differences are zero. But both high rectangles satisfy that the sum of their three actual A rays is zero. The same ordered wrong tags determine the same high diagonal class.

## At most six all-nonzero projected A highs

Here the projected row labels are necessarily r_0,r_1,r_2 in some lane order. Index the corresponding B rays by their row labels. With no use of the exceptional direction, b_i∈B_i and b_0+b_1+b_2=0; each nonzero b_i determines its unique physical lane if it belongs to a lane piece at all. The regular kernel of the sum map B_0⊕B_1⊕B_2→V has vector dimension 2+3+3−5=3. Of its eight vectors at least two are invalid: the zero vector and (0,w,w). Thus at most six regular kernel points have all three B rays nonzero.

If a high instead uses augmented r_0 on lane t, it has b_0=p+w, b_1∈B_{c,1}, b_2∈B_{d,2}, with c,d distinct and not t. If p=0, then b_1+b_2=w forces b_1,b_2∈<w>, hence one zero, impossible. Also b_1+w≠0 since b_1 belongs to lane c whereas w belongs to lane t. Map this augmented high to the same regular kernel atlas via (p,b_1+w,b_2). These mapped points have no zero ray. The map is injective on augmented highs (recover b_1 by adding w, and all lane labels and actual A lifts are unique). No such point can also come from a regular high: b_1+w now has two nonzero lane components in the direct B_1 decomposition, so it belongs to no single B_{c,1}. Thus the combined total of regular and augmented all-nonzero high rectangles is at most six.

## At most three highs with a projected zero A ray

All three projected zero is impossible because then all three wrong tags lie in G, whose only two rank-one tags cannot support a high rectangle. Otherwise the two nonzero projected rays are equal r_i, and the tag of the zero lane is one of g_1,g_2. For its fixed B ray β, the two nonzero lanes require two nonzero B rays at projected label r_i whose sum is β.

- Without the augmentation, β∈B_i and its decomposition into the distinct physical lane pieces B_{c,i} is unique. If it has exactly two nonzero components they determine both nonzero lanes and their tags' B rays; the remaining lane is the zero lane. Hence at most one high for each pair (β,i).
- With an augmentation (only i=0), exactly one lane is t and has the extra w. Thus β∈B_0+w and β+w decomposes uniquely into old B_0 lane components. At least one component in a lane other than t is necessary and there must be exactly one such component. This determines all lanes and both B rays. If β=w the old decomposition is zero, so this is not possible. Ordinary i=0 and augmented i=0 cannot both occur for a fixed β since the cosets are disjoint.
- A nonzero β can lie in two ordinary B groups only for β=w and i=1,2. The coset B_0+w intersects each of B_1,B_2 only at w (which cannot give an augmented high). Since the two physical ghost β_j are distinct, at most one of them allows two projected classes, and the other at most one. All actual A lifts within a given class are unique as proved above.

So at most three rectangles with a projected zero row are available. With the previous six there are at most nine distinct high diagonal classes, contradiction to the required ten.

This closes one full canonical d20 count profile. It does not claim that all d20 or unrestricted binary rank 32 is impossible.
