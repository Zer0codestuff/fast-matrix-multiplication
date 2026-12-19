#!/usr/bin/env python3
"""Systematic two-coset construction through circuits of native C-factor labels."""
from global_pairspan_bucket_candidates import *
from seed_removal_types import circuits
from collections import defaultdict
import argparse

def main(args):
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    G=dict(json.loads((H/'global_pairspan_rank2_complete.json').read_text())['all_buckets'])
    data=circuits(C[:47],args.weight)
    U=sorted(data[args.weight]);totals=Counter();seen=set();out=[]
    for J in U:
        t=len(J);Y0=[]
        def tag(x):return sum(((x>>j)&1)<<i for i,j in enumerate(J))
        assert not xor_words(C[j] for j in J)
        pool={}
        for q,g in G.items():
            B0=defaultdict(list)
            for x in g:B0[tag(x[2]).bit_count()%2].append((x,tag(x[2])))
            for v,W0 in B0.items():
                for size in range(2,min(len(W0),t-1)+1):
                    for L in combinations(W0,size):
                        D=[z^L[0][1] for x,z in L[1:]]
                        if len(system_cols(D))==len(D):
                            pool.setdefault(size,[]).append((q,L,D))
        for p in range(2,(t+1)//2+1):
              q=t+1-p
              for a,b in product(pool.get(p,()),pool.get(q,())):
                if a[0]==b[0] or (p==q and a>b):continue
                if len(system_cols(a[2]+b[2]))!=t-1:continue
                Y=[x for x,z in a[1]+b[1]]
                rows=[(1<<p)-1,((1<<q)-1)<<p];rhs=[0,0]
                for j in J:
                    x=sum((z>>j&1)<<i for i,(u,v,z) in enumerate(Y))
                    if len(system_cols(rows+[x]))>len(rows):rows.append(x);rhs.append(C[j])
                assert len(rows)==t+1
                X=solve_system(rows,rhs,t+1);assert X is not None
                totals['basis']+=1
                T=[(a,b,c) for (a,b,_),c in zip(Y,X) if c]
                for j in range(47):
                    if j in J:continue
                    v=C[j]^xor_words(X[i] for i,item in enumerate(Y) if (item[2]>>j)&1)
                    if v:T.append((A[j],B[j],v))
                T=tuple(sorted(T))
                if T in seen:continue
                seen.add(T);totals[f'length_{len(T)}']+=1
                assert xor_words(rank1(*x,shape) for x in T)==goal
                if len(out)<args.keep:out.append(T)
    W={'circuits':len(U),'counts':totals,'candidates':out}
    (H/f'global_pairspan_plane_circuits_{args.weight}.json').write_text(json.dumps(W,separators=(',',':'))+'\n')
    print(args.weight,len(U),dict(totals),'saved',len(out),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--weight',type=int,choices=(3,4,5),default=3);p.add_argument('--keep',type=int,default=2000);main(p.parse_args())
