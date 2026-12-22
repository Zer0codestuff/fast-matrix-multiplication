# F582. Exact monotone closed-block policy improvement for hybrid homothetic MM

Algorithmic refinement of F581: no exhaustive enumeration of stationary policies merely to certify optimality, and allows ascending/cyclic macro budgets. It starts with classical stops, solves the fixed-policy log-price LP, and changes only a provably improvable closed microscopic block. Finite termination; no polynomial bound on number of improvements. The result is exact for a specified finite paid template catalogue, not unrestricted MM. It extends conceptually Howard-style improvement, but individual phase changes can fail and the correct improvement primitive is a simultaneous price-class block.

## Model / exact arithmetic

Use F581's finite homothetic graph: microscopic shrink q_e>1, macros with group price beta+alpha p_t and alpha<1, physical positive cost model. For exact implementation take q_e=B^k, k positive integer, rational alpha, algebraic B^beta and algebraic bases for external stop/floor constants. Fixed-policy prices are obtainable exactly by the log-linear LP from F581, exponents represented by positive algebraic bases. Equality and order of all weights and price expressions thus decidable by algebraic arithmetic. Analytic improvement/completeness holds for any such real-valued exact data. Known fixed face lower bounds f_s may be tested explicitly.

## Improvement step at current policy price u

For a value z appearing among u_s, look at its phase class E={s:u_s=z}. Do not allow modifying a phase whose price already equals its fixed face lower bound; a child in such an unmodifiable phase of E is still an equal-price child, not an inexpensive exit. Permit these improving-candidate actions on modifiable phases:
- every macro floor beta+alpha u_t is strictly below z, every known external paid floor strictly below z;
- every microscopic phase outside the chosen class has price **strictly below** z (for simplicity equivalently no microscopic destination priced above z; retain all equal-price destinations in E);
- a stop is admissible only if its price is strictly below z, represented by a zero row.

Look for a nonempty B⊆E of modifiable phases with one selected candidate row per s∈B, supported inside B among E children, and rho(M_B(z))<1. This is the strict closed-block test: form the row inequality polyhedron from F579 on E with no allowed rows in unmodifiable phases. Its bounded coordinates are precisely phases admitting a closed subcritical reachable policy; nonemptiness is checked by one exact recession LP per coordinate, and the common block can be recovered by finite-limit/value iteration characterization (solve the capped LP on bounded coordinates using only rows supported there). Row weights exp(−z·log q_e) are algebraic in the arithmetic regime, so no tiny floating point spectral margins are trusted. A phase with no selectable row stays unbounded, as proved by the LP/dummy-row argument of F579. Use any detected block, anywhere among the finitely many levels.

Switch the policy rows only on B. In the new graph, no microscopic edge from B at level z goes to E outside B, and micro price monotonicity means no microscopic cycle can leave B via a cheaper phase. Hence lowering B slightly, keeping all other coordinates unchanged, preserves feasibility of the new fixed-policy LP: internal microscopic rho remains <1 by continuity, the explicit strict paid exit gaps survive, incoming edges/floors from unchanged phases only get cheaper, and previous SCCs of unchanged phases can at most lose vertices/edges. Finitely many face constraints allow a small positive downward step on all of B. The new exact least price vector is therefore ≤ old u in every component and strictly smaller on B.

## Why an impasse is globally optimal within the palette

Let p be the true price vector from F578/F581; always p≤u. If some gap is positive, let Delta=max_s(u_s−p_s)>0. Choose one optimal level p_0 among maximizers, and set
```
I={s : u_s−p_s=Delta, p_s=p_0},    z=p_0+Delta.
```
This I lies in one actual current price class E and no phase in I is at its face floor. If some s∈I stops at price p_s, that strictly cheaper stop is an improving singleton. Otherwise use the lower joint test for the true profiles on I at scalar x=1 with slope p_0. It yields a nonempty B⊆I and lower-eligible rows closed within B among I children, with rho(M_B(p_0))≤1. For a lower-eligible microscopic child t, p_t≤p_0 and u_t≤p_t+Delta≤z; equality forces t∈I and therefore t∈B. For each lower-eligible macro,
```
beta+alpha u_t ≤ beta+alpha p_t+alpha Delta ≤ p_0+alpha Delta < z.
```
Known paid floors are at most p_0<z as well. Finally q_e>1 implies M_B(z) is termwise at most (min q_e)^(−Delta)*M_B(p_0); hence its spectral radius is strictly below 1. This is an improving block detectable from current prices by the above test. The optimum was used **only in the proof of completeness**, not in the algorithm. It is the same strict-gap logic as the hybrid profile comparison, but now constructs an actual stationary policy update.

Every improvement yields a price vector strictly improved in at least one coordinate and never worsened. There are finitely many policies and each has a unique evaluated vector, so none recurs and iteration terminates. At termination the argument gives u=p. Upper witness is the final policy plus fixed-policy feasibility certificates; lower optimality is the absence of an improving block at every current level, certified by the strict row LP. This avoids exhaustive search as an algorithmic strategy, but the theoretical maximum count could still be exponential. Simple finite Markov decision policy-iteration analogies do not directly subsume the positive weighted microscopic branching plus mixed nonlinear macro floor; robust literature clearance still needed.

## Fixtures

1. **Closed block is necessary.** A and B have classical stop, and each has one exact 7-slot Strassen half template assigning *all* its children to the other phase. At price 3, no one-phase update lowers its price holding the other at 3. The 2-state rho=7/8 block switches both, exactly attaining log_2(7). This is an algorithmic safeguard, not an ω improvement.
2. **Ascending budget and feedback.** F581's mixed fixture: A and B each have 6 same-phase Strassen half-slots and one macro slot sent to the other through a half-depth outer program; A macro outer uses 7-Strassen, B macro outer uses 8-classical. Start both classical. Only A is immediately improvable: its macro floor under classical B is (log_2(7)+3)/2<3, whereas B's macro floor with classical A is 3 exactly. After switching A, B is improvable. The two updates yield the exact policy LP values p_A=(2log_2(7)+3)/3, p_B=(log_2(7)+6)/3. Both macro floors now hit their prices; no block remains. At optimum the macro child threshold moves through two distinct prices and back.
3. **Exact rational stress test.** `F582_verify_hybrid_policy_improvement.py` compares the exact improvement rule against exhaustive stationary policy evaluation over a generated 3-state subclass with microscopic self thresholds and one affine macro per action. All coefficients and decisions are rational, no numerical calibration. The 2-state closed-block mathematical fixture is checked independently of this self-only randomized test, which cannot exercise large microscopic blocks.
