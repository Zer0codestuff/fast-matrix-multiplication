# The integral dilation cannot come from independently recabling the inner formulas

The rational ordinary DPS48×Strassen recipe for 8×8 in 336 terms remains nonintegral even if its 48 inner Strassen algorithms are independently replaced by arbitrary 7-product Strassen gauges, and then an arbitrary global (possibly entangling) rational physical isotopy and factor rescalings are allowed. The same holds on the finite closure of this one-sided family. This is stronger than excluding the single physical orbit (D1044), but does not classify the full connected component and does not obstruct the exact integral noncentral construction. The argument also allows general outer matrix-product tapes and any exact inner decomposition of a specified inner block size when the trace obstruction below survives.

## A trace sum immune to every one-sided inner gauge

For atoms T,U let
[
  f(T,U)=operatorname{tr}(A_TB_TC_U)operatorname{tr}(A_UB_UC_T)
]
in cyclic bilinear coefficient ordering. This is an integer polynomial of the two complete atom tensors, not dependent on choices of reciprocal factor scaling, and invariant under a common physical isotopy. For an inner d×d multiplication formula of *any* length with cyclic factors (A_j,B_j,C_j), its exact coefficient identity yields
[
 sum_j (A_j B_j)otimes C_j=dsum_{x,z} E_{xz}otimes E_{zx}.
]
Indeed contract the middle indices of the first and second factors in the standard target; each pair (x,z) then has d identical terms. Pairing this identity against the fixed ((C_i,A_i B_i)) of any single atom from another formula gives
[
 sum_j f(i,j)=d,operatorname{tr}(A_iB_iC_i).
]
In this calculation i can belong to a completely unrelated exact inner scheme, and no coefficient matrix crosses an input.

For accurate DPS48 choose outer labels 32 and 37 (zero-based), whose invariant f is 1/4 by the exact D1044/D892 replay. In the first chosen outer fiber take any nonidentity inner Strassen atom i, whose composed trace is 1 and stays 1 under its arbitrary inner physical basis. Sum the full 8-by-8 mixed trace f of this complete atom with all seven atoms of the second chosen outer fiber. Since each physical coefficient is a Kronecker matrix before the common large basis change, the invariant sum is
[
 rac14 sum_{j=1}^7 f(i,j)=rac14cdot 2=rac12 .
]
This is a fixed polynomial in the ordered complete atoms, intrinsic under all common larger physical bases. Consequently the equality persists on the whole finite closure of the one-sided family. Integral complete atoms yield an integer value, a contradiction (also rules out all-2-integral rational complete atoms). Choosing different exact inner rank-seven factorizations does not exceed this scope over an algebraically closed characteristic-zero field: by de Groote they are Strassen gauges with fixed term trace multiset; along a fixed labeled family the nonidentity choice keeps trace 1.

D1069's independent-vertex substitution therefore accomplishes something genuinely outside this enlarged ordinary recabling family, not just a redistribution of the seven-product leaves. This does not claim that every possible nested strategy fails integrality; it keeps the outer 48 atoms fixed up to common physical isotopy. In larger grains the arithmetic obstruction is only the actual value d times the chosen inner atom trace times the outer f; one must not assume it stays fractional when d is divisible by 4.
