"""Finite dimension≤3 exact checks for the structured W color obstruction."""
from pathlib import Path
from collections import Counter
import itertools,json
from binary425_D109_single_axis_tangent import bits
from binary425_D182_complete_rank28_double_orphan_lift import xorall
from binary425_D189_rank32_no_new_physical_column_lift import submask
from binary425_D114_pair_span_exact_hyperplanes import quick_rank

def tr(M,a,b):
    return sum(((M>>(b*i+j))&1)<<(a*j+i)for i in range(a)for j in range(b))
def prod(A,B,d):
    return sum(((sum(((A>>(d*i+k))&(B>>(d*k+j)))&1 for k in range(d)))%2)<<(d*i+j)for i in range(d)for j in range(d))
X={}
for d in range(1,4):
    C=Counter();E=[]
    I=sum(1<<((d+1)*i)for i in range(d))
    for R in range(1<<(d*d)):
        if quick_rank(20,[(R>>(d*i))&((1<<d)-1)for i in range(d)])!=d:continue
        L=[M for M in range(1<<(d*d))if M==prod(R,tr(M,d,d),d)]
        n=len(L);assert n&(n-1)==0;C[n.bit_length()-1]+=1
        if n==1<<(d*(d+1)//2):E.append(R)
    assert max(C)==d*(d+1)//2 and E==[I]
    X[d]=dict(C)

# In the only unequal critical block 2×3, at rank 3 the fixed subspace
# is the symmetric 2×2 block and the twist there is the identity.
# For each image f(z) of the last test column in an arbitrary 4-space,
# enumerate the exact image matrices and the span of their rank-one points.
Y={}
for f in range(16):
    alt=(1<<1)|(1<<3)
    def image(a,x):
        M=alt if a else 0
        for i in bits(x):M^=1<<(3*i+2)
        for i in bits(f):
            for j in bits(x):M^=1<<(3*i+j)
        return M
    G=[image(a,x)for a in (0,1)for x in range(4)]
    assert len(set(G))==8
    R=[M for M in G if quick_rank(8,[(M>>(3*i))&7 for i in range(4)])==1]
    d=quick_rank(12,R)
    assert d<=2
    Y[f]=d
out={'fixed_space_nullity_census':X,'unequal_critical_2x3_rankone_span_max':max(Y.values()),'unequal_critical_2x3_by_f_z':Y}
Path('binary425-D221-twisted-swap-rank-control.json').write_text(json.dumps(out,indent=2)+'\n')
print(out,flush=True)
