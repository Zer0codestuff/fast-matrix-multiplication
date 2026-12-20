# A global three-plane syndrome bound for binary M425

For an exact 32-slot decomposition of M425 use D263/D272/D273's x,y,z,w, D, L and Q=Mat(4,5)/L. In particular w counts high slots (rank two on both input factors), y orthogonal rank-one×rank-one, and z mixed. We have D≤12, dim L≤D, x≤2D, d=z+2w, x≥56−2d. The span K of the three wrong-inner coordinates after physical quotient has dimension q≤12−D: the original wrong-inner span has dimension 12, of which the D independent low wrong directions disappear. All targets in Q remain inner identity multiples.

## Full identity supply available from a prescribed syndrome space

Write a projected inner coefficient matrix as four Q coordinates P00,P01,P10,P11. Use wrong coordinates
  (x0,x1,x2) = (P01,P10,P00+P01+P10+P11).
They lose exactly the identity direction. Write s=x0+x1+x2=P00+P11 and identify an inner matrix with (x0,x1,x2;P00). A projected bad term (mixed or orthogonal) belongs to one of the rank-one inner-row or inner-column planes because at least one original input has physical rank one. There are exactly three possible wrong images, the coordinate planes, with two linear lifts each:
  missing x0: allowed P00 = 0 or s;
  missing x1: allowed P00 = 0 or s;
  missing x2: allowed P00 = x0 or x1.
Indeed x0=0 comes from A0=0 or B1=0, x1=0 from A1=0 or B0=0, x2=0 from A0=A1 or B0=B1; direct substitution gives these lifts. This is a linear-plane relaxation, so it remains necessary when physical rank-one outer products constrain the actual terms further.

Let K_i be the intersection of K with coordinate plane i, and R the span of traces s of the three K_i. Let H be the set of (e,f,g) such that (0,f,g) belongs to K_0, (e,0,g) to K_1, and (e,f,0) to K_2. Then the identity-direction space in the span of all allowable bad lifts is exactly
  R + {e : (e,f,g) ∈ H}.
To see this, the difference between the two lifts at any one syndrome is its trace, supplying R. Modulo R choose the zero P00 lift in planes 0 and 1 and x0 in plane 2. A zero total syndrome after aggregating the three plane contributions means exactly the three vectors built from (e,f,g) above, by comparing their coordinates. Their lifted sum has P00=e. Both inclusions follow.

For each (e,f,g)∈H the images of e,f,g in Q/R agree, because each of their pairwise sums is a trace in R. If the common image has span dimension h, the reductions of K_0 and K_1 modulo R contain respectively (0,u,u) and (u,0,u) for every common u, two disjoint h-dimensional subspaces. Thus 2h≤q. Writing t=dim R, the actual bad identity contribution has dimension at most t+h, at most q+floor(q/2). More sharply, t is at most the rank of trace on all of K, which can be lowered by independent orthogonal syndromes. For q=2, reaching 3 requires the triangle of three nonzero syndromes and e,f,g linearly independent (then the traces give two dimensions, while e contributes a third). For q=1 no triangle can exist.

The full projected span still contains all 20−dim L identity directions. Adding the w high terms can increase the identity subspace by at most w. Hence
  20−dim L ≤ w + rank(tr|K) + floor(q/2).
In particular w≥8−floor((12−D)/2); using D≥28−d gives d+2w≥32. No physical symmetry or seed is assumed.

## Two new near-extremal consequences

**d=19:** The inequality forces w≥7. If w=7 then z=5, and (x,y) is one of (18,2),(19,1),(20,0). Here D≤10 (D=11 gives w≥8). If D=9 then x=18,y=2 and L is direct, hence dim Q=11, and q≤3. The displayed inequality forces q=3, and exactly all seven bad projections independent, since the total projected span dimension is 11+3=14 and at most 14 non-low slots survive. Each orthogonal bad syndrome is nonzero (an inner fixed-line lift with zero syndrome is zero); the two syndromes are distinct, since a trace-zero rank-one inner scalar lift is unique. They are therefore independent trace-zero vectors in K. This reduces trace rank to ≤1, contradicting the inequality. If D=10, then the inequality forces dim L=10 and q=2, and the triangle must supply 3 bad identities. All three of its wrong syndromes have nonzero trace by independence of e,f,g. Any orthogonal slot would have to vanish after physical quotient. But the raw 12-dimensional wrong space maps to dimension 2 with exactly the original D=10 low span in the kernel. A raw orthogonal wrong vector occupies two lanes with the same nonzero physical dyad, so cannot be in that kernel because the L_i sum directly. Hence y=0,x=20. In this sole w=7 case all five mixed projections must be independent (20−10+2=12 total); there are 3 nonzero syndromes of respective occupancies 2,2,1, with the two distinct lifts in each doubled syndrome on opposite input sides.

**d=20:** The inequality forces w≥6. If w=6 then z=8, D≤8, x≥16 forces D=8, x=16 and y=2; again L is direct. Here dim Q=12, q≤4, and to supply six bad identities the inequality forces q=4. All ten bad projections then must be independent (total projected dimension reaches 12+4=16). The two orthogonal syndromes are nonzero and distinct for the same uniqueness reason as above, hence trace rank ≤2. The displayed bound now permits only 2+2=4 bad identities, a contradiction. So d=20 requires w≥7 as well.

This is a global structural narrowing of the 32–33 interval, not a proof of rank 33. Note that uniqueness for a shared orthogonal syndrome does not assume the fixed inner rays agree: an orthogonal projected term has form P⊗u with rank-one trace-zero P, and the other scalar lift P+I is invertible.
