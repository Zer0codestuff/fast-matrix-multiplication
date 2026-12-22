# The periodic-cover separation tolerates quantitative vertex mixing

This is a distinct, still restricted comparator extending the
coordinate-preserving C908/C935 price on the *same* witnessed
graphs of RR-SUNIT-INTERCEPT-PERIODIC-RANDOM-COVER-SHARP-SEPARATION.md.
An exact dense-call compiler may take any number of dense
M×h×N calls, whose virtual input rows/columns are arbitrary
fixed linear combinations of physical rows/columns on their
own input side. Permit arbitrary lane transforms, off-mask
cell outputs, arbitrary fixed output mixing, and overlapping
calls. Charge each call separately at the rank of its whole
dense format. Count only original physical vertices in the
supports of its virtual rows and columns; no restriction on
how many lanes from a vertex enter. This does not assume each
virtual product must use one physical vertex, but still does not
cover unrestricted shared nonlinear tapes.

Suppose every virtual left row uses at most s_L physical left
vertices and every virtual right column at most s_R physical
right vertices. Over any data coefficient field, on the masks
of the periodic-cover theorem the price is at least
```
       Ω( E w / (s_L + s_R + s_L s_R / log Q) ).
```
More generally use the averages s_{L,c},s_{R,c} of these
support sizes over the virtual rows and columns of an individual
call c. The necessary weighted inequality is
```
 E w ≤ O(1) sum_c R_c [s_{L,c}+s_{R,c}+s_{L,c}s_{R,c}/log Q].
```
Here Q is the affine label field size, not the number of data
coefficients. The bound holds on arbitrary retained submasks
of the chosen covers, since their rectangular edge envelope
continues to hold.

## 1. Rank capacity of one mixed call

For a fixed physical left vertex i, let m_i count the virtual
rows in which i occurs; for a right j, let n_j count its
virtual column occurrences. Project the bilinear coefficient
of a specified output (i,j) onto the w lane variables of those
two physical vertices. The contribution from this call is
```
               sum_{u,v} lambda_uv A_{u,i}^T B_{v,j},
```
where A_{u,i}, B_{v,j} are h-by-w fixed lane coefficient maps
and lambda_uv are the output linear coefficients for this edge.
Only the m_i rows and n_j columns enter. Stack the two families
of maps. The coefficient matrix factors with outside sizes
w×(h m_i) and (h n_j)×w and middle block matrix
(lambda_uv I_h), hence has ordinary matrix rank at most
min(w,h m_i,h n_j). If h'=min(h,w), this is at most
h'·min(m_i,n_j), including zero support. No assumption of
uncancelled products or disjoint terms is used. The required
physical lane pairing is the w×w identity, so over all calls
these capacities must sum to at least w on each specified edge.

## 2. Level decomposition and dense charge

Let L_A=sum_i m_i=s_L M and L_B=sum_j n_j=s_R N for this
call, using the actual average supports if necessary. Put
A_r={i:m_i≥r}, B_r={j:n_j≥r}. The capacity sum for the call
is at most h' sum_r e(A_r,B_r). On the periodic-cover masks
the simultaneous rectangle envelope is
```
 e(U,V) ≤ [|U||V|/w+C(|U|+|V|) log N_q]/log(1+D/w).
```
Thus combine sum |A_r|=L_A, sum |B_r|=L_B and
sum |A_r||B_r|≤L_A L_B to get
```
  h' sum_r e(A_r,B_r)
     ≤ [h' L_A L_B/w + C h'(L_A+L_B) log N_q]/log(1+D/w).
```
The entire dense rank charge R satisfies R≥MN, R≥Mh', R≥Nh'
by basic flattenings. Since h'≤w, log N_q=O(log Q) and
log(1+D/w)=Ω(log Q) on the chosen family, the displayed
quantity is at most O(R [s_L+s_R+s_L s_R/log Q]).
Sum the edge-wise requirements and the call-wise bound.

Consequently any bounded-rank-overhead dense-call realization
at polynomial widths must have some call whose **average**
mixing depth on one input side is Ω(sqrt(w log Q)); if right
rows remain unmixed (s_R≤1), some left average must be Ω(w).
This rules out uniform polylogarithmic vertex mixing just as it
rules out the strictly coordinate-preserving model, and gives
a quantitative reason the fast arithmetic's matching tape
cannot be replaced by only local row/column encodings.
It neither bounds the number of external setup operations nor
an unrestricted matrix multiplication tensor rank.
