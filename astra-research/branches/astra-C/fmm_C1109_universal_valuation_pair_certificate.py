from fmm_C1099_quaternion_confluent_balance_scout import reducer,add,mul
from itertools import combinations
import json
ids=range(7)
tri=list(combinations(ids,3))
pairs=list(combinations(ids,2))
tri_index={t:i for i,t in enumerate(tri)}
pair_index={t:i for i,t in enumerate(pairs)}
T=lambda t:{tri_index[tuple(sorted(t))]:1}
def rhs(k,I):
    H=tuple(x for x in ids if x!=k and x not in I)
    return add(T(I),T(H),*[mul(T(P+(k,)),-1) for P in list(combinations(I,2))+list(combinations(H,2))])
eq=[]
for k in ids:
    iset=list(i for i in tri if k not in i)
    seed=rhs(k,iset[0])
    eq.extend(add(rhs(k,I),mul(seed,-1)) for I in iset[1:])
r,_=reducer(eq)
assert len(r)==14
M=[{pair_index[p]:1 for p in combinations(I,2)} for I in tri]
rM,_=reducer(M)
assert len(rM)==21
for e in eq:
    assert not add(*(mul(M[i],a) for i,a in e.items()))
print('universal triangle functions',len(tri),'equations',len(eq),'rank',len(r),'pair span dimension',len(rM))
def profiles(n,lo=1):
    if n==0:yield ()
    for i in range(lo,n+1):
        for p in profiles(n-i,i):
            yield (i,)+p
data=[]
for p in profiles(7):
    if len(p)<3:continue
    g=tuple(h for h,n in enumerate(p) for _ in range(n))
    mm=[M[j] for j,I in enumerate(tri) if len({g[i] for i in I})>1]
    rank=len(reducer(mm)[0])
    assert rank==(20 if p==(1,1,5) else 21)
    data.append({'profile':p,'mixed_triangle_rows':len(mm),'mixed_triangle_rank':rank})
print(json.dumps(data,indent=2))
with open('C-FMM-1109-UNIVERSAL-VALUATION-CONTROLS.json','w') as f:json.dump({'base_rank':len(r),'pair_rank':len(rM),'profiles':data},f,indent=2)
