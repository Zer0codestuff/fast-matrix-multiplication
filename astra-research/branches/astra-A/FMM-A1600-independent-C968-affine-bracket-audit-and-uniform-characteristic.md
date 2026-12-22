# A1600 — Independent C968 §§3–5 audit, and the same integer lower bound in characteristic q

Audited `../astra-C/C-FMM-968-mixed-affine-matched-border-asymptotic.md`, SHA 97539926be77b29f93c4b8881d87c6791908eaed170a833d67e8a2d65f89cb22. **Pass.** The proof is about the mixed sparse alternating bracket tensor, not the physical bilinear product or standard matrix multiplication. In addition, the same stated nonmodular lower bound (q^3+q^2-q+1) holds in coefficient characteristic q too.

## Equation and rank audit

- The two active swaps are (i,j,s)→(i,s,j) and (i,j,s,b)→(s,j,i,b+(i−s)/j). Three repetitions of the first swap followed by the second give the stated translation. Its nonzero nature follows from the quadratic equation for intersection with a line on the hyperbola; transitivity genuinely needs index q prime. For repeat i use (f_{i,b,j;i}=f_{i,b,i;j}=X_{b+1}) and (f_{j,b,i;i}=X_{b+j/i}); the Y formula is reversed. These give the two unsheared differences with u=1−i/j, v=1−j/i. The difference-operator determinant is ((Z^u-Z^v)(1-Z^{-u-v})). Both factors have a simple zero at 1 for a nonopposite pair, including in characteristic q, so the two functions are affine in that characteristic before the slope equations. The slopes then vanish by (u^2-v^2
e0).
- The shearing shift (Delta=(i-j)(1/s+(1-i-j)/(ij))) is as stated. In characteristic q, nonzero differences of the polynomial evaluations have distinct degrees (s-1<q), with nonzero coefficient (sDelta). Therefore function independence is valid on the q evaluation points. For a triple with an opposite pair, the two nonopposite tests cannot both have zero shift: if s=−i their cyclic difference first gives j=1/2, but then (z(i,j,s)=i^2
e0). The repeated cases (s=i,j) give the nonzero factors (1-i,1-j). C968's nonmodular qth-root recurrence holds even if coefficient characteristic is 2: (1-z
e0), and the shifts by 2 and 4 are in the odd index prime.
- In the opposite case, the two contributions coming from the left a=1 comparison are ((r_iX)(b-d+2)-(r_iX)(b-d)) and ((r_jY)(b+d+2)-(r_jY)(b+d)). This yields the ledger equation with shift 2d. The char-q recurrence loses exactly the two potentially singular directed edges y=0 and −2d, leaving at most two path initial values plus the two constants. The separate A0/A1 comparison at active right ξ_j has the advertised X argument y+2 and Y argument y; all-equal terms cancel exactly. At a=0,x=0 the all-equal coordinate compares (Z_i(b)) and (Z_i(b+1)); the second comparison gives the nontrivial shift of r_i, so the kernel injects into the ledger.
- The rank estimate follows from the elementary rank bound q+1 for an exterior multiplication map of one atom and closedness of the rank conditions. Its ceiling is (q^3+q^2-q+1-lfloor(H+1)/(q+1)floor). C968's (Hle2(q-3)) indeed gives the weaker stated char-q integer bound. Nothing assumes the truncated equations are sufficient for the kernel.

## Improved char-q ledger bound

For an opposite pair choose i even, j=q−i odd, and set (Y_y=X_y+C_0). Retain the A0/A1 equation from C968 in char q:
[
 (y^i-(y+2)^i) X_{y+2} + (y^i-(y-2)^i)Y_y=0
]
and its reversal for (j,Y,X). At (y=0) they give (X_2=-Y_0, Y_2=X_0), hence (X_0=0) because q is odd. At (y=-2), the i equation reads ((2^i-4^i)Y_{-2}=0). If (2^i
e1), this gives (Y_{-2}=0) and (X_{-2}=-C_0). The j equation at the same point now gives (-4^j C_0=0). Thus (C_0=0) and (X=Y). If (X_y=0), the two equations force (X_{y+2}=0): the coefficients (y^i-(y+2)^i) and (y^j-(y+2)^j) cannot both vanish. At y=0 or −2 this is immediate; otherwise the ratio y/(y+2) would have order dividing gcd(i,j)=1. Starting at X0, transitivity gives X=Y=0.

There remain at most (lfloor(q-3)/operatorname{lcm}(2,operatorname{ord}_{mathbb F_q^	imes}(2))floor) exceptional even indices i (the largest even allowed by j∈I is q−3). For q=3,5 there are none. For q≥7 the denominator is at least 6: order 1,2,4 could only occur at q≤5; order 3 gives lcm 6. Keep C968's upper dimension four per exceptional pair. Thus (Hle 4lfloor(q-3)/6floorle q-1), and the ceiling proves (q^3+q^2-q+1) also in coefficient characteristic q. This does **not** claim all exceptional ledgers vanish uniformly.

Artifact `fmm_a1600_C968_opposite_characteristic_audit.py` independently checks the exact opposite-ledger equations in characteristic q for 28 index primes through 109: 697 pairs, 15 exceptional by the elementary criterion, and zero remaining ledger dimension in these controls. The finite computations are not used in the theorem.
