#!/usr/bin/env python3
"""Enrich external dyad balls with all rank-two differences of sparse old supports."""
from pairframe_isotopies import *
from seed_removal_types import circuits,span_basis
import argparse
def main(args):
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    D=[mat(a,b) for a,b in zip(A,B)]
    E={}
    for i,x in enumerate(D[:47]):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in E:E[k]=(x,z);break
            u,v=E[k];x^=u;z^=v
        assert x
    def quo(x):
        z=0
        for k in sorted(E,reverse=True):
            if x>>k&1:u,v=E[k];x^=u;z^=v
        return x,z
    seen=set();G={};count=Counter()
    def split2(u):
        if u in seen:return False
        R=[(u>>(16*j))&65535 for j in range(16)]
        Y=list(system_cols(R).values())
        if len(Y)!=2:return False
        seen.add(u)
        X=list(system_cols([sum((v>>j&1)<<i for i,v in enumerate(R)) for j in range(16)]).values())
        assert len(X)==2
        B0={0,*Y,Y[0]^Y[1]}
        for a,b in product((*X,X[0]^X[1]),(*Y,Y[0]^Y[1])):
            h=mat(a,b)
            if set(((u^h)>>(16*j))&65535 for j in range(16))-B0:raise ValueError('bad chart')
            if len({((u^h)>>(16*j))&65535 for j in range(16)}-{0})!=1:continue
            q,k=quo(h)
            if q:G.setdefault(q,set()).add((a,b,k))
        return True
    for i,j in combinations(range(48),2):split2(D[i]^D[j])
    old_rank2=len(seen)
    for k in range(3,args.depth+1):
        if k==3:J=combinations(range(47),3)
        else:
            bags=set()
            for Z in (A,B):
                for a,S in circuits(Z[:47],k).items():
                    for I in S:
                        for U in combinations([i for i in range(47) if i not in I],k-a):bags.add(tuple(sorted(I+U)))
            J=bags
        for I in J:
            a=len(system_cols([A[i] for i in I]));b=len(system_cols([B[i] for i in I]))
            if a+b>k+3:continue
            w=xor_words(D[i] for i in I);count[f'checked{k}']+=1
            if a+b<=k+2 and split2(w):count[f'direct{k}']+=1
            if split2(w^D[47]):count[f'complement{k}']+=1
        print(k,{key:v for key,v in count.items() if key.endswith(str(k))},'buckets',Counter(map(len,G.values())),flush=True)
    H0=Counter(map(len,G.values()))
    out={'rank2_initial':old_rank2,'rank2_total':len(seen),'difference_count':count,'counts':H0,'at_least_three':[sorted(g) for g in G.values() if len(g)>=3],'all_buckets':[[q,sorted(g)] for q,g in sorted(G.items())]}
    (H/f'global_pairspan_rank2_sparse_{args.depth}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('done',len(seen),dict(H0),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--depth',type=int,default=5,choices=(3,4,5,6));main(p.parse_args())
