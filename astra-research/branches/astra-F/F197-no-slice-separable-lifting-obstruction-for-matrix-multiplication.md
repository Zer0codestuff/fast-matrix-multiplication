# F197 — Matrix multiplication has no slice-separable first-carry obstruction

**Theorem.** For arbitrary rectangular matrix multiplication, any prime p, and *any* prescribed exact decomposition D modulo p, every first-order lifting dual phi of matrix-flattening rank one in even **one** of its three legs evaluates the carry to zero. Consequently any obstructing dual has all three marginal ranks at least two and CP rank at least three. In fact no dual whose CP rank equals all three marginal ranks can obstruct at any rank. This proves universally, not just for the five rank47 seeds, why the rank-one obstruction search in F192 necessarily failed. It is not a statement that modular MM algorithms always lift.

Use cyclic trace coordinates T(A,B,C)=tr(ABC), with rectangular spaces. After cyclic rotation write phi=alpha⊗P. Use a minimal matrix rank factorization P=sum_{j=1}^t beta_j⊗gamma_j, where the beta and gamma families are each independent over the residue field. Denote by A, B_j, C_j the actual input matrices represented by these covectors. Let D_i=a_i⊗b_i⊗c_i, and suppose phi annihilates the tangent of every D_i.

1. Vary each of a_i,b_i,c_i in turn. We obtain for every i
    sum_j beta_j(b_i) gamma_j(c_i)=0,
    alpha(a_i) beta_j(b_i)=0,
    alpha(a_i) gamma_j(c_i)=0 for every j.
The last two families hold by the stated independence. Sum the corresponding pair contractions against the exact modular T. This says
    A B_j=0, C_j A=0 for every j, and sum_j B_j C_j=0.
Put B=[B_1 ... B_t] and C=[C_1; ...; C_t] in a widened intermediate dimension. Thus AB=BC=CA=0 modulo p.

2. Three cyclic linear maps with consecutive compositions zero over a field can be lifted to a genuine zero-composition cyclic complex mod p². At each vertex choose a basis for its incoming image, extend through its outgoing kernel, then choose outgoing preimages of the chosen neighboring image basis for a complement. In these bases each arrow is a partial identity between the relevant blocks and the three consecutive products are literally zero over Z. Lift the basis changes invertibly mod p² and transform back. Splitting the widened B,C back into blocks now gives lifts of A,B_j,C_j with sum_j tr(A B_j C_j)=tr(ABC)=0 precisely mod p².

3. Use these lifts as the dual covectors and any lifts of D's factors. Each original summand evaluates mod p² to
    alpha(a_i) × sum_j beta_j(b_i) gamma_j(c_i).
If alpha(a_i) is zero mod p, the second factor is zero mod p by Step 1, so the product vanishes. Otherwise both beta and gamma evaluations vanish termwise mod p, giving the same conclusion. Thus the lifted dual evaluates the original tape to 0 mod p², and evaluates the target to 0 by Step 2. Their difference is p times the carry, so phi(Q_D)=0. The calculation does not depend on either choice of lifts.

The same argument works in a commutative local ring modulo the square of its maximal ideal, with an arbitrary residue field and carry taking values in the ideal quotient rather than being divided by p. A square-zero product vanishes exactly as above, and all lifted changes of basis are invertible. No hypothesis about the size or symmetry of the modular decomposition is used.

If a dual has CP length t with all three marginal ranks t, every family of its t vectors is independent. The tangent equations then imply that *each* of its CP summands separately annihilates J_D (vary each of the three legs and use independence in the free-mode output). Its evaluation of the carry is zero by this theorem, so their sum is zero. In particular a CP-length-two obstruction is impossible: either a marginal rank is one, handled directly, or every margin has rank two, handled by independence.

The widening trick is specific to the trilinear matrix product trace. It explains an otherwise misleading computational avenue: any test that first contracts one physical input marginal and then attempts to detect the lifting obstruction by an arbitrary matrix functional necessarily returns zero, even if the full Jacobian quotient obstructs. A surviving method must be genuinely coupled across all three modes. At CP length three, the only still plausible combination has all marginal ranks≥2 and at least one marginal rank 2; no conclusion about that case is asserted here.

Independent replayer recursive-poison/trace_zero_complex_replay.py tests complete tiny square cases, selected rectangular instances and freely varied mod-p² lifts, as falsification rather than the universal proof. No priority claim or publication.
