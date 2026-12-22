# F230 — A higher-order lifting obstruction, with an explicit 5×5×5 rank jump

A first-carry lift check is not sufficient even when the binary exact rank is attained. The explicit integral tensor below has rank **7 over F₂ and Z/4**, rank **8 over Z/8 and every higher 2-power residue ring**, rank **8 over Q and Q₂**, and rank **7 over R and C**. Its displayed seven-slot binary decomposition lifts modulo 4 but cannot lift to the same target modulo 8, even if those binary residues are abandoned and any seven-slot decomposition is allowed. This is an ordinary order-three tensor, not a rank result for the matrix-multiplication tensor. A squared-chain variant gives arbitrarily deep first failure with linear-size ingredients.

## Tiny explicit tensor

Use identity-anchor block W=[I₃ Y; X Z], with stars x,y,z,w and
    X=[[x,1,0],[-1,1,w]],  Y=[[y,1],[0,−z],[1,1]],
    Z=[[5,0],[0,−1]].
Let M₀ be the fixed part with the four stars set to zero. The actual scalar stars in positions (0-based) are (3,0):x, (4,2):w, (0,3):y, (1,4):−z. The 5×5×5 tensor is M₀⊗e₀+Σ_{j=1}⁴ E_j⊗e_j, with E_j the corresponding distinct coordinate masks. A completion of Schur rank zero has
    xy=5, x−z=0, −y+w=0, −1−z+w=−1.
Thus x=y=z=w and x²=5. Residue solutions are x=1 mod2 and x=1 or 3 mod4; there is none mod8. Over R/C one can use sqrt(5), over Q no solution, and a Q₂ root would be a unit and hence give a root mod8, again impossible.

## Exact rank readback over the local residue rings, not only over fields

For any exact formula in the 5-dimensional C space, the star projections of its coefficient bank span all four mask coordinates after reduction modulo two, since the four distinct E_j are linearly independent. Over a 2-power local ring the chosen pivot minor is a unit, so there is a central contraction functional ell with ell(e₀)=1 annihilating the four full C pivot vectors. (Over a field, use ordinary spanning.) Contracting leaves a completion W and removes the four chosen product dyads. Its top-left anchor is I₃, so at least another three dyads are necessary over the binary field, hence over the local ring as well. If the total count is seven, W factors as a product of an outer 5×3 matrix and a 3×5 matrix. Their 3×3 anchor factors multiply to I₃ and are both invertible over any of these commutative rings; consequently Z=XY follows by the block identities. The same proof over fields gives rank≥7 and at rank seven the same Schur equations. This is just unit-pivot linear algebra, not a division by 2 argument or a nonminimum projector assumption.

Conversely, any valid W factors as [I;X][I,Y] and yields three product slots in the central slice. Add four literal coordinate mask slots with factors E_j and decoders e_j−v_j e₀, for the actual scalar star value v_j. Choosing x=y=z=w=1 therefore gives an explicit seven slots working mod4, with fixed binary residues. Over the integers the same trial misses only the (3,3) tail by 4, so one additional E_(3,3)⊗4e₀ supplies an exact eight-slot tensor, over every ring. Over R/C the exact root yields seven. This proves all rank assertions.

Separate direct replay constructs both tapes and checks all 125 entries exactly / modulo four, exhausts the small star equations for moduli 2,4,8,16, and stores the complete explicit tensor and both tapes. It does not infer a lower bound from searching those tapes; the unit-pivot proof covers arbitrary factorizations.

## Arbitrarily deep earliest failure

For each r≥1 prescribe a chart whose equations are
    x_{i+1}=x_i²  (i=0,…,r−1),     x_r=1+2^{r+1}.
A direct integer-linear-size chart exists: each x_i has one master Y star and a private column. In the actual test column d_{i+1}, place a fresh Y occurrence of x_i in latent L together with X-star t; put X coefficient −1 at master x_{i+1}. The product tail then computes t·x_i−x_{i+1}. Give L a fixed 1 in a fresh read column c; a second private Y occurrence of −x_i in that column has fixed X coefficient +1 in the product row, so the c tail is t−x_i. Tie each signed Y occurrence to the master by a distinct-column bridge as in D705: a separate X row with fixed terms at the occurrence and master, and a private latent T with two fixed unit Y entries and one X-star w. The two tails impose w=v_occ and w=±v_master; a fixed read entry of an occurrence produces just its fixed constant in that private tie row. No other X row uses that bridge, hence only the intended tests arise. The final row with fixed X coefficient +1 on the last master tests the stated odd constant. Each step uses a fixed number of stars, rows and columns. Tensorize with one coordinate mask per star and let R,τ denote the resulting anchor size and star count.

The all-ones assignment completes the chart modulo 2^{r+1}. In any candidate completion modulo 2^{r+2}, the odd final value forces x₀ odd. For odd x, x²≡1 (mod 8), and each subsequent squaring raises the guaranteed valuation of x^{2^j}−1 by at least one, so x₀^{2^r}≡1 (mod 2^{r+2}), contradicting the final constant. The same unit-pivot readback proves rank R+τ through modulus 2^{r+1}, no such rank at higher 2-power moduli (reduce to the first failing ring), and rank R+τ+1 there because the all-ones trial can be corrected by one product at the final tail cell. It also gives an integral length-(R+τ+1) tape. Over R an exact root completes at R+τ. Over Q no rational root: any rational solution to x^{2^r}=integer is an integer; for r=1, 5 is not a square, and for r≥2, 1+2^{r+1}<2^{2^r}. The first-carry diagnostic at the original binary tape is therefore strictly weaker than arbitrary-depth preservable lift.

Files: `f230-higher-modulus-obstruction/replay_5cube_rank_and_depth.py` and adjacent result JSON, including square-chain scalar diagnostics for r=1,…,13. No conjecture about FMM exponent or public novelty is asserted.
