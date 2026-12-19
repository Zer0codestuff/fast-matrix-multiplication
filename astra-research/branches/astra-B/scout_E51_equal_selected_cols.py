"""Oblique upper crop after the lower-cut E51 lift: equal selected C columns, independent A ghosts."""
from pathlib import Path
from collections import defaultdict, Counter
from itertools import combinations
from functools import cache
from fractions import Fraction as F
import json,sys,gzip,time,hashlib
from compile_E35_odd_steiner import E,System
from audit_E38_exact_pair_union import apply
from merge_weighted_pairs_exact import load,read,normalize,norm,combine,write
HERE=Path(__file__).resolve().parent

def run(path,K):
    start=time.monotonic();p=Path(path);assert all(K[i]<K[i+1]for i in range(len(K)-1))
    with gzip.open(p,'rt')as f: S,r=load(f);U=tuple(read(l)for l in f)
    W=json.loads(p.with_name(p.name.removesuffix('.txt.gz')+'-tags.json').read_text())
    a,b,c=S
    results=[]
    for size in range(2,len(K)+1):
        for J in combinations(K,size):
            for h in J:
                x=[u for u in J if u!=h];Q={j:i for i,j in enumerate(k for k in range(a)if k not in x)};an=len(Q)
                cp={j:Q[h if j in x else j]for j in range(a)}
                hdict={j:i for i,j in enumerate(x)};m=len(x)*b
                @cache
                def TC(v):
                    D=defaultdict(int)
                    for i,z in v:
                        k,j=divmod(i,a);D[k*an+cp[j]]+=z
                    return tuple((j,v)for j,v in sorted(D.items()) if v)
                def TA(v):
                    A={};G=defaultdict(int)
                    for i,z in v:
                        j,k=divmod(i,b)
                        if j not in x:A[Q[j]*b+k]=F(z)
                        if j==h:
                            for q in range(len(x)):G[q*b+k]-=z
                        elif j in x:G[hdict[j]*b+k]+=z
                    return A,{i:F(z)for i,z in G.items()if z}
                H=defaultdict(list);support=[];stat=Counter();seed=[]
                for i,(w,(A,B,C)) in enumerate(U):
                    V=TC(C)
                    if not V:stat['C_zero']+=1;continue
                    AA,G=TA(A)
                    if not G:
                        if not AA:stat['A_fixed_zero']+=1;continue
                        seed.append(i)
                    else:
                        q=G[min(G)];H[tuple((j,v/q)for j,v in sorted(G.items())),tuple((j,-v/q)for j,v in sorted(AA.items()))].append(i)
                    support.append(i)
                R=[(dict(A),dict(B),V)for (A,B),V in H.items()];Z0=[i for i,(_,B,V)in enumerate(R)if not B]
                def bfs(order):
                    X=System();selected=[]
                    for i in order:
                        A,B,V=R[i];t,_=X.add(A,B,i)
                        if t>0:selected.append(i)
                        if len(X.R)==m:break
                    S=X.solution(m);D=set()
                    for i,(A,B,V) in enumerate(R):
                        F=dict(B)
                        for j,v in A.items():apply(F,S[j],-v)
                        if not F:D.update(V)
                    return len(support)-len(D),S,D,selected
                p0=set(range(len(R)));Z1=[i for i in p0 if i not in set(Z0)]
                p1=sorted(Z1,key=lambda i:(-len(R[i][2]),len(R[i][1]),len(R[i][0]),i))
                p2=sorted(range(len(R)),key=lambda i:(-len(R[i][2]),len(R[i][1]),len(R[i][0]),i))
                p3=sorted(range(len(R)),key=lambda i:(-len(R[i][2]),len(R[i][0]),len(R[i][1]),i))
                cand=[bfs(V)for V in [Z0+p1,p2,p3]]
                best=min(cand,key=lambda q:q[0]);rank,S,D,V=best
                rec=dict(merged=J,anchor=h,rank=rank,physical=[an,b,c],constant_pruned_baseline=len(support)-sum(len(R[i][2])for i in Z0),C_zero=stat['C_zero'],A_fixed_zero=stat['A_fixed_zero'],ghost_vars=m,independent=len(V),cohort_histogram=dict(Counter(len(q)for q in H.values())),other_paths=[q[0]for q in cand],seconds=time.monotonic()-start)
                print(rec,flush=True)
                V=tuple((U[i][0],TA(U[i][1][0]),U[i][1][1],TC(U[i][1][2])) for i in support if i not in D)
                rec.update(completion=[[(j,str(v))for j,v in sorted(w.items())]for w in S])
                results.append(rec)
        rows=[u for u in results if len(u['merged'])==size]
        print('best at size',size,min((u['rank'],u['merged'],u['anchor'])for u in rows),flush=True)
    (HERE/f'B-E51-EQUAL-SELECTED-COLS-{p.name.removesuffix(".txt.gz")}.json').write_text(json.dumps(results,indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],tuple(map(int,sys.argv[2].split(','))))
