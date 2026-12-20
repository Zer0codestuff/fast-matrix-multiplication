"""Exact macro splits of mixed half/thin colour congruence masks."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import json
from regroup_E35_band_matched import leaves
from E35_odd_Cstar_ferrers_price import r1
L=leaves()
def atlas(h):
    rows=((1,0,0),)*3
    cs=tuple((1,1,0)if (k-1)%3<h else (0,1,0)for k in range(3))
    V=tuple(t for t in product(range(3),repeat=3)if not any(rows[i][t[i]] and cs[(i+1)%3][t[(i+1)%3]]for i in range(3)))
    def rect(V):
        I={t:k for k,t in enumerate(V)};C=[]
        for S in product(range(1,8),repeat=3):
            K=[tuple(i for i in range(3)if s>>i&1)for s in S];U=tuple(product(*K))
            if any(t not in I for t in U):continue
            M=sum(1<<I[t]for t in U);C.append((M,K))
        return C
    P=[t for t in product(range(3),repeat=3)if t not in V]
    return V,rect(V),P,rect(P)
@lru_cache(None)
def plan(d,m,h,even=False):
    S=(2*d,2*d+int(not even),2*d+int(not even));W=tuple((m,m,n-2*m)for n in S);V,C,P,F0=atlas(h)
    def minsplit(X,D):
        B=[[]for t in X]
        for A,Q in D:
            T=tuple(sum(W[k][j]for j in Q[k])for k in range(3));cost=L[tuple(sorted(T))]
            for i in range(len(X)):
                if A>>i&1:B[i].append((cost,A,Q,T))
        @lru_cache(None)
        def rec(K):
            if not K:return 0,()
            i=(K&-K).bit_length()-1
            z=min((c+rec(K^A)[0],A,Q,T)for c,A,Q,T in B[i]if not A&~K)
            return z[0],(z[2:],*rec(K^z[1])[1])
        return rec((1<<len(X))-1)
    val,W0=minsplit(V,C);restored,Wr=minsplit(P,F0);return val,W0,restored,Wr
def run(h,even=False):
    tested=[]
    for d in range(10,48):
        for m in range(8,d-1):
            S=(2*d,2*d+int(not even),2*d+int(not even))
            raw=r1(d) if not even else ((2*d)**3+9*(2*d)**2+17*(2*d)+12)//3; o=L[S]
            old=14*m*(m-1)*(m-2)//6
            q=L[m,m,m];a=q+(4-h)*m*(m-1)
            if a>=old:continue
            A=4*h*m*(m-1)+(0 if even else (4 if h==1 else 6))*m-(0 if even else 2*h)
            R=raw-A-16*m*(m-1)*(m-2)//6+q+m*(m-1)
            if R>=o:continue
            s,T,restore,Wr=plan(d,m,h,even);b=min(s,o)
            tested.append(dict(d=d,m=m,shape=S,candidate=R,split=s,ordinary=o,control=b,masked_gain=b-R,restored_rank=R+restore,restored_gain=o-R-restore,exact_geometric_partition=T,restore_partition=Wr))
    Q=sorted(tested,key=lambda j:-j['masked_gain']);K=sorted(tested,key=lambda j:-j['restored_gain'])
    V,C,_,_=atlas(h)
    J=dict(half=h,tested=len(tested),macro_rectangles=len(C),macro_cells=len(V),num_masked_wins=sum(j['masked_gain']>0 for j in Q),num_restored_wins=sum(j['restored_gain']>0 for j in K),first_masked=Q[:25],first_restored=K[:10],small_exact_targets=sorted((x for x in Q if x['masked_gain']>0),key=lambda q:(q['d'], -q['masked_gain']))[:20],scope='exact partition optimum over the disjoint 3^3 macro-cells of the literal triply masked geometry, using the same pinned L table for all rectangles, plus ordinary full price; does not exclude other masked algorithms')
    Path(f'B-E35-CSTAR-MIXED-HALF{h}-EXACT-MACRO-PARTITION-MATCHED-cap96'+('-even'if even else '')+'.json').write_text(json.dumps(J,indent=2)+'\n');print({k:v if k not in ('first_masked','first_restored','small_exact_targets')else [{x:y for x,y in a.items()if x not in ('exact_geometric_partition','restore_partition')}for a in v[:8]]for k,v in J.items()},flush=True)
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]),'--even'in sys.argv)
