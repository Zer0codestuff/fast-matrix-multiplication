#!/usr/bin/env python3
"""Build binary rank48 frames using three or more extra dyads in one coset."""
from pairframe_isotopies import *
from random import Random
import argparse
def solve_system(rows,rhs,k):
    P={}
    for x,y in zip(rows,rhs):
        while x:
            j=x.bit_length()-1
            if j not in P:P[j]=(x,y);break
            u,v=P[j];x^=u;y^=v
        if not x:return None
    if len(P)!=k:return None
    X=[0]*k
    for j in range(k):
        x,y=P[j];X[j]=y^xor_words(X[i] for i in bits(x^(1<<j)))
    return X
def main(args):
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    G=json.loads((H/'global_pairspan_rank2_buckets.json').read_text())['at_least_three']
    rng=Random(args.seed);count=Counter();out=[];seen=set()
    for _ in range(args.tries):
        g=rng.choice(G)
        w=rng.randint(3,len(g));Y=rng.sample(g,w);E=bool(rng.randrange(2))
        if args.greedy:
            J=list(range(47));rng.shuffle(J);missing=[];V=[]
            for j in J:
                x=sum((((Y[r][2]^Y[0][2])>>j)&1)<<(r-1) for r in range(1,w))|((1<<(w-1)) if E else 0)
                if len(system_cols(V+[x]))==len(V):continue
                V.append(x);missing.append(j)
                if len(missing)==w-1+int(E):break
            if len(missing)!=w-1+int(E):continue
            if not E:missing.append(47)
            missing.sort()
        else:
            missing=sorted(rng.sample(range(48),w));E=47 not in missing
        bits0=[(1<<w)-1];rhs=[0]
        for j in missing:
            if j==47:continue
            bits0.append(sum((item[2]>>j&1)<<i for i,item in enumerate(Y))|((1<<w) if E else 0))
            rhs.append(C[j])
        X=solve_system(bits0,rhs,w+int(E))
        if X is None:continue
        count['basis']+=1
        T=[(a,b,c) for (a,b,k),c in zip(Y,X) if c]
        for j in range(47):
            if j in missing:continue
            v=C[j]^(X[-1] if E else 0)^xor_words(X[i] for i,item in enumerate(Y) if item[2]>>j&1)
            if v:T.append((A[j],B[j],v))
        if E and X[-1]:T.append((A[47],B[47],X[-1]))
        T=tuple(sorted(T))
        if T in seen:continue
        seen.add(T);count[f'length_{len(T)}']+=1
        assert xor_words(rank1(*t,shape) for t in T)==goal
        if len(T)<=46:
            out.append(T);print('UNEXPECTED SOFT RANK',len(T),flush=True);break
        if len(T)<48:continue
        D=[len({t[m] for t in T}) for m in range(3)]
        if min(D)==48:count['isolated']+=1
        if any(sum(x==y for x,y in zip(a,b))>=2 for a,b in combinations(T,2)):
            count['mergeable']+=1;continue
        count['no_immediate_merge']+=1
        if len(out)<args.keep:out.append(T)
    X={'attempts':args.tries,'counts':count,'seed':args.seed,'candidates':out}
    (H/f'global_pairspan_bucket_candidates_{args.seed}.json').write_text(json.dumps(X,separators=(',',':'))+'\n')
    print(dict(count),'saved',len(out),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seed',type=int,default=201);p.add_argument('--tries',type=int,default=4096);p.add_argument('--keep',type=int,default=500);p.add_argument('--greedy',action='store_true');main(p.parse_args())
