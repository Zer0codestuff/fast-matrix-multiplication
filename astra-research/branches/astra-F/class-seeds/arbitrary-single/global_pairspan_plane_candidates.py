#!/usr/bin/env python3
"""Positive hunt outside the paired frame, using two exterior coset directions."""
from global_pairspan_bucket_candidates import *
from seed_removal_types import circuits
def main(args):
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    G=dict(json.loads((H/'global_pairspan_rank2_buckets.json').read_text())['all_buckets'])
    rng=Random(args.seed);Qs=list(G);heavy=[q for q in Qs if len(G[q])>=3]
    seen=set();count=Counter();out=[]
    loops=sorted(set.union(*circuits(C[:47],5).values())) if args.guided else []
    for _ in range(args.tries):
        q,p=rng.sample(heavy if rng.randrange(3) else Qs,2)
        groups=[G[q],G[p]]
        if (q^p) in G and rng.randrange(2):groups.append(G[q^p])
        Y=[];ctrl=[0,0]
        for j,g in enumerate(groups):
            w=rng.randint(2,len(g)) if len(groups)==2 else rng.randint(1,len(g))
            mask=((1<<w)-1)<<len(Y)
            if j in (0,2):ctrl[0]|=mask
            if j in (1,2):ctrl[1]|=mask
            Y.extend(rng.sample(g,w))
        w=len(Y);E=bool(rng.randrange(2));k=w+int(E);rows=ctrl[:];rhs=[0,0]
        J=list(range(47));rng.shuffle(J);missing=[]
        def coeff(j):return sum((item[2]>>j&1)<<i for i,item in enumerate(Y))|((1<<w) if E else 0)
        X={j:coeff(j) for j in J}
        dependent=False
        if loops:
            P=system_cols(ctrl);K=loops[:];rng.shuffle(K)
            for circuit in K:
                if len(circuit)>k-1 or not member(P,xor_words(X[j] for j in circuit)):continue
                if len(system_cols(ctrl+[X[j] for j in circuit]))!=len(circuit)+1:continue
                missing=list(circuit);dependent=True
                for j in circuit:
                    x=X[j]
                    if len(system_cols(rows+[x]))>len(rows):rows.append(x);rhs.append(C[j])
                break
        for j in J:
            if j in missing:continue
            if len(rows)==k:break
            x=X[j]
            if len(system_cols(rows+[x]))==len(rows):continue
            rows.append(x);rhs.append(C[j]);missing.append(j)
        if len(rows)!=k:continue
        L=solve_system(rows,rhs,k);assert L is not None
        if not dependent:
            cand=[j for j in J if j not in missing and xor_words(L[i] for i in bits(X[j]))==C[j]]
            if not cand:continue
            missing.append(rng.choice(cand))
        else:
            assert all(xor_words(L[i] for i in bits(X[j]))==C[j] for j in missing)
        assert len(missing)==w-1+int(E)
        count['basis']+=1
        T=[(a,b,c) for (a,b,_),c in zip(Y,L) if c]
        for j in range(47):
            if j in missing:continue
            v=C[j]^(L[-1] if E else 0)^xor_words(L[i] for i,item in enumerate(Y) if item[2]>>j&1)
            if v:T.append((A[j],B[j],v))
        if E and L[-1]:T.append((A[47],B[47],L[-1]))
        T=tuple(sorted(T))
        if T in seen:continue
        seen.add(T);count[f'length_{len(T)}']+=1
        assert xor_words(rank1(*t,shape) for t in T)==goal
        if len(T)<=46:
            out.append(T);print('UNEXPECTED SOFT RANK',len(T),flush=True);break
        if len(T)<48:continue
        if any(sum(x==y for x,y in zip(a,b))>=2 for a,b in combinations(T,2)):
            count['mergeable']+=1;continue
        count['no_immediate_merge']+=1
        if all(len({t[m] for t in T})==48 for m in range(3)):count['isolated']+=1
        if len(out)<args.keep:out.append(T)
    X={'attempts':args.tries,'counts':count,'seed':args.seed,'candidates':out}
    (H/f'global_pairspan_plane_candidates_{args.seed}.json').write_text(json.dumps(X,separators=(',',':'))+'\n')
    print(dict(count),'saved',len(out),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seed',type=int,default=201);p.add_argument('--tries',type=int,default=4096);p.add_argument('--keep',type=int,default=500);p.add_argument('--guided',action='store_true');main(p.parse_args())
