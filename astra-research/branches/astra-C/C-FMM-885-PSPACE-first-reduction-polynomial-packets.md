# C885 · The first reachable reduction is PSPACE-complete even for polynomially many products per move

**Candidate theorem with proof, pending independent audit.** In ordinary N-square matrix multiplication, from one given initially irreducible exact decomposition of fixed length, ask whether one can reach a decomposition with a reduction while only performing arbitrary same-count refactors of up to \(\lfloor N^\alpha\rfloor\) products at a time. This is PSPACE-complete over F₂ for every fixed rational \(0<\alpha<2\), and for literal strict-ternary integer formulas for every fixed rational \(0<\alpha<2/5\). Both the usual shared-factor reduction and the existence of an exact reducing packet of ≤k products are valid target predicates; positive cases need just **one 2→1 merge** after the fixed-level path. For strict ternary exact reducing packets the replacement factors are required strict ternary as well. The same one-endpoint statement descends to the physical symmetry quotient by path lifting and invariance of the target predicate. No rank or exponent improvement is claimed.

The repository at commit 458fcf82dcc4d3cf482bd939202715054240e3f7 proves this for two-term refactors, using a single conditional A/B trigger in a null circuit. Distinct rays alone do not control a larger packet: the trigger can belong to the **span** of several core factors without being one of them. The construction below replaces ray separation with whole-packet marginal separation. It uses C881 literal atom splitting and high-girth wires, and the C882/C883 ballast at the respective coefficients and arity range. Expected move complexity is polynomial in the source size for fixed α. Primary source: [Hearn–Demaine configuration-to-edge NCL](https://erikdemaine.org/papers/NCL_TCS/paper.pdf).

## 1. Designated incidence and the replicated probe

Subdivide every NCL edge into a wire as in C881. For its designated edge choose the new terminal incidence on the old **initial tail**. This terminal first receives the edge weight precisely when the wire becomes uniform in the opposite direction: a partial wire contributes no incoming weight at either old endpoint. Thus the original edge can reverse iff the chosen incidence can attain outward bit \(u=0\). Denote its old latent anchor index by K and its associated orientation column by d. Use an odd number \(H>k\) of probe copies (smallest such, so H≤k+2). For each j introduce three fresh latent indices J,L,M, three outer A rows a,z,p, and two outer B columns b,w; the names are disjoint between copies.

The rank-completion model is the same \([I;X][I,Y]\) with an identity anchor, specified tail, and one unit mask per star. These are precisely the new entries, with unspecified entries zero:
\[
\begin{array}{c|l}
 X & X[a,K]=1,\ X[a,J]=-1,\ X[a,L]=1;\
     X[z,K]=1,\ X[z,J]=t,\ X[z,M]=t';\
     X[p,J]=s,\ X[p,L]=s'\\
 Y & Y[J,d]=u',\quad Y[J,b]=\beta,\quad Y[L,b]=\beta',
     \quad Y[J,w]=Y[L,w]=Y[M,w]=1.
\end{array}
\]
The stars are \(t,t',s,s',u',\beta,\beta'\). New tails in rows a,z,p and columns d,b,w are all zero. In old test columns the a,z tails copy the fixed Y-row of K, the p tail is zero. Old rows have zero in new columns; new rows have zero in other new copies' columns and old orientation columns other than d. There are no tail stars. The extra tail equations are exactly
\[
 u'=u,\quad \beta'=\beta,\quad u+t u'=0,\quad t\beta=0,\quad t+t'=0,\quad
 s u'=0,\quad s\beta+s'\beta'=0,\quad s+s'=0 .
\]
They impose no new restriction on base orientation/witness states: set \(t=-1,t'=1,\beta=\beta'=s=s'=0,u'=u\) throughout the base paths. Every minimum core list is still anchored as in the repository: U is the exact span of unit mask dyads, the compressed rank-one rays form R projector classes, and each set of representatives gives a legitimate completion. The core itself has rank R+dim U because every legal canonical state realizes that lower bound.

## 2. Strong marginal obstruction before the designated flip

If a completion has \(u=1\), the equations force \(t=-1\), \(\beta=\beta'=0\), \(s=s'=0\), in every copy. Hence every p-row of X and every b-column of Y vanish. If all readbacks of a minimum core list have u=1, **every** term of nonzero anchor compression has zero at all p_j in its first factor and at all b_j in its second factor: select that term as representative, so its factors are lifted by exactly that completion's X,Y up to scaling.

A term of zero anchor compression has its actual rank-one AB dyad in U. The only possible supports in row p_j of U are the two anchor columns J_j,L_j, pairwise disjoint as j varies. Thus the first factor of any such term can see **at most one** p_j. Likewise the second factor can see at most one b_j, because the allowed X-anchor rows J_j,L_j for that outer column are pairwise disjoint across copies. This argument only uses support of the rank-one dyad: a nonzero opposite factor would have to live in the intersection of two disjoint supports. It applies to arbitrary refactored mask representations, not just individual unit masks.

The eventual trigger A* has nonzero coefficient at every p_j, and B* at every b_j. Therefore before the designated flip **neither can lie in the corresponding marginal of any packet of at most k core terms**. This is stronger than absence of the two literal rays.

## 3. Exact positive route and ternary trigger

During every NCL move keep the auxiliary gate in its base state from §1. The source orientation flip on the designated edge involves the two old incidence slots K,L_old and the new Y[J_j,d] masks; their joint change in Y is rank one (one actual column d). With endpoint witnesses chosen zero, expose
\[
             A_K-A_{L_{\rm old}}+\sum_j A_{J_j}
        = e_K-e_{L_{\rm old}}+\sum_j e_{J_j}.
\]
The additional a_j and z_j coefficients of K cancel against the −1 entries of J_j (since t=−1); the p_j coefficients are zero. Sequential basis shears on the active e0 bank and the equally oriented mask bank sharing d expose the same combination, then one transfer changes d by the usual delta. Undo all exposures. Each \(B_{J_j}-B_K\) has d-coefficient zero and private w_j, and \(B_{L_{\rm old}}+B_K\) uses the complementary outward bits and distinct endpoint tests, so all signs are still ternary. Other edge/witness switches are the original ones: new fixed rows/columns on the old incidence K do not overlap one another under those switches.

Now \(u=u'=0\), and in each copy activate in this order, using two ordinary exposures, one transfer, and undo for each:
1. Set \(t=t'=0\) by exposing \(B_J-B_M=e_J-e_M\) while β=0 and the w entries agree; transfer +z to J and −z to M, using the two X masks on row z.
2. Set \(\beta=\beta'=1\) by exposing \(A_J+A_L=e_J+e_L\) (the a entries cancel, t=s=0), using the two Y masks on column b; transfer +b to both indices.
3. Set \(s=1,s'=-1\) by exposing \(B_J-B_L=e_J-e_L\) since b,w entries now both agree and d is zero, using the two X masks in row p.

All complementary combinations are ternary: the shared copied entry cancels, and otherwise only the two disjoint latent slots and their indicated private rows/columns occur. This yields active J factors \(A_j=e_{J_j}-a_j+p_j\), \(B_j=e_{J_j}+b_j+w_j\), with pairwise disjoint supports within each bank. Form the literal
\[
 A_*=A_1+\cdots+A_H,\qquad
 B_*=B_1+(B_2-B_3)+(B_4-B_5)+\cdots+(B_{H-1}-B_H).
\]
Its paired anchor scalar is 1 over Z, not merely nonzero after mod2. To expose this pair integrally, extend the distinguished slot 0 by the next two slots 1,2. Three elementary active shears on the common e0 are:
\[
 \begin{array}{ll}
 A_1\leftarrow A_1+A_2,&B_2\leftarrow B_2-B_1,\\
 A_2\leftarrow A_2+A_0,&B_0\leftarrow B_0-B_2,\\
 A_0\leftarrow A_0+A_1,&B_1\leftarrow B_1-B_0 .
 \end{array}
\]
With sequential use of the updated values, the distinguished slot becomes \(A_0+A_1+A_2,\ B_0+B_1-B_2\) in the old factors, and all other intermediate coefficients are 0,±1. Iterate over disjoint fresh pairs. The small exact sparse replay fmm_C885_probe_full_ternary_replay.py verifies the entire target flip/activation/trigger sequence after every shear for H=1,3,5, including equality of the whole signed tensor and ternarity, with different old endpoint test columns. It does not replace the source wire argument.

## 4. Null circuit, arbitrary packet rigidity, and the two decision problems

Add a separate zero circuit with distinguished term \(A_*\otimes B_*\otimes C_*\) where C* is exterior. Take C883's single-tag binary moment curve, or C882's binary reduction of the integral signed cube, with **k+1**-wise independence of its nonzero feature columns. Insert three independent linear images of its feature coordinates; map the distinguished node to A*,B*,C*, respectively, and the remaining basis vectors to fresh exterior coordinates. This is an exact null tensor by the same moment identity (over Z for the signed cube). For the ternary cube choose the distinguished node at a first coordinate unit: only its degree-one coordinate is nonzero there, so map that original coordinate to A*,B*,C*, all other basis coordinates to independent disjoint units. Every actual circuit factor is ternary. Use signs in C; the distinguished C may carry either sign.

Modulo core + the distinguished node, any ≤k **other** circuit factors in each leg remain independent: otherwise the corresponding feature columns would give a relation with the distinguished one, contrary to (k+1)-wise independence. Place the residual ballast of C881/C882/C883 in a further disjoint coordinate complement, with quotient independence modulo core plus the entire circuit. The usual square tape is then the embedded core, this zero circuit, and the exact coated decomposition of the **ordinary square minus the core** (a zero circuit needs no compensation).

Suppose the source NCL instance cannot reverse the edge. Inductively all readbacks of the current minimum core list lie in the starting component, so u=1 in every readback. For any proposed packet of ≤k terms, first project off core and the whole circuit to isolate the ballast coefficients. Then project modulo core and the distinguished node to isolate the nondistinguished circuit coefficients. Finally the distinguished factor cannot belong to the selected core marginal in either A or B by the p/b obstruction (nor in C by exteriority). Thus **every** selected noncore factor is part of an independent bank modulo the selected core marginal in every leg. C881 literal atom splitting fixes all selected noncore terms and keeps core minimal. For the new core list align shared readback representatives; \(\operatorname{rank}\Delta Y\le\lfloor k/2\rfloor\) as in C881. Restricting \(\Delta Y\) to the old incidence rows and old orientation columns still bounds the number of wire-edge changes, even if an endpoint were to activate auxiliary Y entries. The girth lemma sequences the batch, and projecting partial wires gives a legal old source path. Each single-class representative adjustment is legal for the same reason. Thus all new readbacks lie in the starting component and maintain the induction. There is no circular assumption that an arbitrary ambient path stayed in the core.

Every ≤k packet now has rank equal to its count, so no exact reducing packet of that arity is available. Nor can there be a published shared-factor reduction of any size: no outside term shares a factor ray with another term before the trigger, and a reduction solely within core contradicts its minimality. At the initial canonical input the same two exclusions apply because u=1 and the readback is unique. If the source is positive, lift its wire-edge moves using only ternary two-term shears, activate H probes, and expose the literal trigger. Merge it with the distinguished null-circuit product by their common A*,B*, replacing the two C's by their sum. The two C coordinates are disjoint, so the resulting atom is nonzero and ternary when relevant.

## 5. Complexity, calibration and scope

The replicated probe adds O(k) coordinate dimensions and unit masks. Its circuit has O(k³) terms and fits together with the other feature/physical core dimensions in the sizing of C882 or C883. For the binary exponent use \(N=(S+C)^p,\ p>1/(2-\alpha), k=\lfloor N^\alpha\rfloor\) from C883, which fits the O(Sk) expanded core alongside O(k log(Ak)) ballast. For strict ternary use the C882 bounds with α<2/5. Every tape is polynomial-length for fixed α. PSPACE membership for the first-reduction problem uses fixed-count finite states, and either a grouped-rank test for the published reduction or a nondeterministic guess/verification of a smaller same-tensor packet. For the symmetry quotient, any orbit path lifts to literal moves from the original start, and either property of admitting a reduction is invariant under the ordinary physical symmetries; the upper test needs no group identification. The known source case k=2, elementary anchor readback, and positive basic shears are inherited; new ingredients are the replicated **marginal** probe, signed GL3 trigger lift, and guarded circuit/ballast separation under growing packet arity.
