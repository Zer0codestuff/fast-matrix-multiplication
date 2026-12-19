# No catalyst needed: two independent jobs cost exactly 17 calls, not 18

Let `T=MM(16,3,3) ⊕ MM(40,2,2)`. Count calls to a fixed **ordinary 4×4 by 4×4 multiplication**, with arbitrary linear preprocessing and postprocessing. All calls are independent tensor summands; this count is not scalar bilinear rank, running time, or a claim about a sequential algorithm that uses non-linear intermediate values.

One job costs exactly **9** such calls, while **two independent jobs together cost exactly 17**. These minima hold even if a competitor is allowed a border restriction. Unlike the [catalytic construction](CATALYST.md), this saving needs no auxiliary tensor and no limit. It is an explicit strict failure of additivity of this fixed-resource call count for a tensor and a second copy of itself.

## Lower bound

For `k` jobs, all outside variable-space dimensions give at least `8k` independent MM4 calls. At exactly `8k` the slice rank is saturated. The [transport criterion](TRANSPORT.md) forces every width-4 source row to be made from widths 3 and 2. Since `4=2+2` is the only choice, no width-3 block can be produced. Thus the necessary count is at least `8k+1` even on the border.

## Matching construction at two jobs

For each job do four calls as follows. In each call put the 3×3 right operand in the leading block of the middle trace matrix. Give the four source rows four distinct target rows; over the four calls this completes all 16 rows of the first product. There is also one unused diagonal position. Fill it in the four calls with `B[0,0], B[0,1], B[1,0], B[1,1]`, respectively, of the second, independent 2×2 right operand. For the call handling `B[j,l]`, use `A[i,j]` and `C[l,i]` for the extra column/row of the two outer matrices, for each `i=0,1,2,3`. Summing the four calls now also completes four rows of the second product. All cross-block entries of the middle matrix are zero.

The remaining 36 rows of each second product form nine groups of four. One MM4 call holds **two** independent groups by putting their 2×2 right operands in the two diagonal blocks. For two jobs there are 18 groups, which fill 9 calls. The total is `2·4+9=17`, exactly the lower bound. In general the same scheme gives `4k+ceil(9k/2)=ceil(17k/2)`; this need not be optimal when `k>2`.

The verifier expands every coefficient using literal 4×4 matrices of target variable labels. At two jobs there are 608 distinct required ordered trace terms, each with coefficient 1, and no extra terms. Run `python3 -B batch.py | cmp - batch.json`.
