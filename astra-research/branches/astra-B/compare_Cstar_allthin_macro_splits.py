"""Fair all-thin matched macro partition plus restored full-shape price."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import json
from regroup_E35_band_matched import leaves
from E35_odd_Cstar_ferrers_price import r1
L=leaves()
V=tuple(t for t in product(range(3),repeat=3)if not any((t[i],t[(i+1)%3])==(0,1)for i in range(3)))
assert len(V)==18;I={t:k for k,t in enumerate(V)}
C=[]
for S in product(range(1,8),repeat=3):
    K=[tuple(i for i in range(3)if s>>i&1)for s in S];U=tuple(product(*K))
    if any(t not in I for t in U):continue
    M=sum(1<<I[t]for t in U);C.append((M,K))
C=tuple(sorted(C,key=lambda q:(-q[0].bit_count(),q[0])))
@lru_cache(None)
def plan(d,m):
    S=(2*d,2*d+1,2*d+1);W=tuple((m,m,n-2*m)for n in S);B=[[]for t in V]
    for A,X in C:
        D=tuple(sum(W[k][j]for j in X[k])for k in range(3));cost=L[tuple(sorted(D))]
        for i in range(len(V)):
            if A>>i&1:B[i].append((cost,A,X,D))
    @lru_cache(None)
    def rec(K):
        if not K:return 0,()
        i=(K&-K).bit_length()-1
        z=min((c+rec(K^A)[0],A,X,D)for c,A,X,D in B[i]if not A&~K)
        return z[0],(z[2:],*rec(K^z[1])[1])
    val,decor=rec((1<<len(V))-1);return val,decor
def run():
    tested=[]
    for d in range(10,48):
        for m in range(8,d-1):
            S=(2*d,2*d+1,2*d+1)
            raw=r1(d);o=L[S]
            old=14*m*(m-1)*(m-2)//6
            q=2*L[m,m,m];a=q+6*m*(m-1)
            if a>=old:continue
            R=raw-16*m*(m-1)*(m-2)//6+a-3*m*(m-1)
            if R>=o:continue
            s,T=plan(d,m);b=min(s,o)
            restore=sum(L[tuple(sorted((m,m,n)))]for n in S)
            tested.append(dict(d=d,m=m,shape=S,candidate=R,split=s,ordinary=o,control=b,masked_gain=b-R,restored_rank=R+restore,restored_gain=o-R-restore,exact_geometric_partition=T))
    Q=sorted(tested,key=lambda j:-j['masked_gain']);K=sorted(tested,key=lambda j:-j['restored_gain'])
    J=dict(tested=len(tested),macro_rectangles=len(C),macro_cells=len(V),num_masked_wins=sum(j['masked_gain']>0 for j in Q),num_restored_wins=sum(j['restored_gain']>0 for j in K),first_masked=Q[:25],first_restored=K[:10],small_exact_targets=sorted((x for x in Q if x['masked_gain']>0),key=lambda q:(q['d'], -q['masked_gain']))[:20],scope='exact partition optimum over the disjoint 3^3 macro-cells of the literal triply masked geometry, using the same pinned L table for all rectangles, plus ordinary full price; does not exclude other masked algorithms')
    Path('B-E35-CSTAR-ALLTHIN-EXACT-MACRO-PARTITION-MATCHED-cap96.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('first_masked','first_restored','small_exact_targets')else [{x:y for x,y in a.items()if x!='exact_geometric_partition'}for a in v[:8]]for k,v in J.items()},flush=True)
if __name__=='__main__':run()
