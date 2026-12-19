#!/usr/bin/env python3
"""Positive hunt with three independent extra cosets and 5 omitted old dyads."""
from global_pairspan_bucket_candidates import *
from seed_removal_types import circuits,span_basis
def main(args):
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    q0=next(x for x in json.loads((H/'all_15_pairspan_rank2.json').read_text()) if x['name']=='AT47' and x['mode']==F['mode'])
    def mat(a,b):return sum(b<<(16*i) for i in bits(a))
    D=[mat(a,b) for a,b in zip(A,B)];W={}
    for i,x in enumerate(D[:47]):
        z=1<<i
        while x:
            k=x.bit_length()-1
            if k not in W:W[k]=(x,z);break
            y,u=W[k];x^=y;z^=u
        assert x
    def syn(x):
        for j in sorted(W,reverse=True):
            if x>>j&1:y,z=W[j];x^=y
        return x
    M=[]
    for z,r in q0['masks']:
        if r!=2:continue
        X=xor_words(D[i] for i in bits(z));Y=[(X>>(16*j))&65535 for j in range(16)]
        bb=list(system_cols(Y).values());aa=list(system_cols([sum(((w>>j)&1)<<i for i,w in enumerate(Y)) for j in range(16)]).values())
        L=[]
        for a,b in product((*aa,aa[0]^aa[1]),(*bb,bb[0]^bb[1])):
            Z=X^mat(a,b);Q=[(Z>>(16*j))&65535 for j in range(16)];nz=set(Q)-{0};s=syn(mat(a,b))
            if len(nz)!=1 or not s:continue
            u=sum(bool(x)<<j for j,x in enumerate(Q));v=next(iter(nz))
            if (a,b)<(u,v):L.append((s,(a,b),(u,v)))
        M.append((z,min(z.bit_count(),48-z.bit_count())>2,L))
    loops=circuits(C[:47],5)
    cand=set()
    for k,L in loops.items():
        for I in L:
            for J in combinations([i for i in range(47) if i not in I],5-k):
                U=tuple(sorted(I+J))
                if len(system_cols([C[i] for i in U]))==3:cand.add(U)
    rng=Random(args.seed);R={};out=[];counts=Counter();seen=set()
    for J in sorted(cand):
        C0=[C[j] for j in J]
        rows=set(sum(((c>>z)&1)<<i for i,c in enumerate(C0)) for z in range(16))
        K=system_cols(rows)
        if len(K)!=3:continue
        U={xor_words(v for i,v in enumerate(K.values()) if w>>i&1) for w in range(8)}-{0}
        V=[]
        for z,exotic,SS in M:
            q=sum(((z>>j)&1)<<i for i,j in enumerate(J))
            if q in U:V.extend((z,q,exotic,s,a,b) for s,a,b in SS)
        R[J]=V
    for _ in range(args.tries):
        J=rng.choice(tuple(R));V=R[J]
        Y0=[x for x in V if x[2]]
        if not Y0 or len(V)<3:continue
        Y=[rng.choice(Y0)]+rng.sample(V,2)
        if len(system_cols([y[1] for y in Y]))!=3 or len(system_cols([y[3] for y in Y]))!=3:continue
        rows=[];rhs=[]
        for i,j in enumerate(J):
            z=sum((y[1]>>i&1)<<k for k,y in enumerate(Y))
            if len(system_cols(rows+[z]))>len(rows):rows.append(z);rhs.append(C[j])
        X=solve_system(rows,rhs,3);assert X and all(X)
        T=[(*a,c) for y,c in zip(Y,X) for a in y[-2:]]
        for j in range(47):
            if j in J:continue
            c=C[j]^xor_words(X[i] for i,y in enumerate(Y) if y[0]>>j&1)
            if c:T.append((A[j],B[j],c))
        T=tuple(sorted(T))
        if T in seen:continue
        seen.add(T);counts[f'length_{len(T)}']+=1
        assert xor_words(rank1(*x,shape) for x in T)==goal
        if len(out)<args.keep:out.append(T)
    X={'attempts':args.tries,'five_missing_types':len(R),'counts':counts,'candidates':out}
    (H/f'global_pairspan_three_cosets_{args.seed}.json').write_text(json.dumps(X,separators=(',',':'))+'\n')
    print(len(R),dict(counts),'saved',len(out),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--seed',type=int,default=201);p.add_argument('--tries',type=int,default=6000);p.add_argument('--keep',type=int,default=1400);main(p.parse_args())
