#!/usr/bin/env python3
"""Rank47 one-coset escape surgery guided by circuits of the third factors."""
from global_pairspan_bucket_exhaustive import *
from seed_removal_types import circuits
def main():
    F=json.loads((H/'global_pairspan_switches.json').read_text())[0];A,B,C=frame(F)
    G=[g for q,g in json.loads((H/'global_pairspan_rank2_complete.json').read_text())['all_buckets'] if len(g)>=3]
    H0=automorphisms();terms=[tuple(sorted((a,b) for a,b,k in g)) for g in G];idx={t:i for i,t in enumerate(terms)}
    assert len(terms)==len(idx)
    # E=47 can be present or absent; keep the omitted-centre stabilizer so our circuit labels are unchanged.
    H0=[h for h in H0 if h[-1][47]==47]
    assert len(H0)==12
    def map_term(T,h):
        d,P,Q,I,J,s=h;a,b=T;x=mm(mm(P,a),I);y=mm(mm(Q,b),J)
        return (x,y) if d=='direct' else (trans(y),trans(x))
    loops=circuits(C[:47],6)
    loops={k:sorted(T) for k,T in loops.items()}
    ct=Counter();out=[];seen=set()
    for gi,g in enumerate(G):
        g=sorted(g)
        O=[idx[tuple(sorted(map_term(t,h) for t in terms[gi]))] for h in H0]
        if min(O)!=gi:continue
        L=[h for h,z in zip(H0,O) if z==gi]
        E0={tuple(t[:2]):i for i,t in enumerate(g)}
        M=[(tuple(E0[map_term(t[:2],h)] for t in g),h[-1]) for h in L]
        for w in range(3,len(g)+1):
          for I in combinations(range(len(g)),w):
            Z=[tuple(sorted(p[i] for i in I)) for p,s in M]
            if min(Z)!=I:continue
            R=[s for z,(p,s) in zip(Z,M) if z==I]
            Y=[g[i] for i in I]
            for E in (False,True):
              n0=w-1+int(E);groups=defaultdict(list);label={}
              for j in range(47):
                x=sum((((Y[r][2]^Y[0][2])>>j)&1)<<(r-1) for r in range(1,w))|((1<<(w-1)) if E else 0)
                label[j]=x
                if x:groups[x].append(j)
              for d in range(3,n0+2):
                if E and d%2:continue
                for cir in loops[d]:
                    L0=[label[j] for j in cir]
                    if xor_words(L0) or len(system_cols(L0))!=d-1:continue
                    for rest in combinations(groups,n0+1-d):
                        if len(system_cols(L0+list(rest)))!=n0:continue
                        for J in product(*(groups[j] for j in rest)):
                            if set(J)&set(cir):continue
                            missing=tuple(sorted(cir+J+(() if E else (47,))))
                            if any(tuple(sorted(s[i] for i in missing))<missing for s in R):continue
                            ctrl=(1<<w)-1;rows=[ctrl];rhs=[0]
                            for j in missing:
                                if j==47:continue
                                x=sum((item[2]>>j&1)<<i for i,item in enumerate(Y))|((1<<w) if E else 0)
                                if len(system_cols(rows+[x]))>len(rows):rows.append(x);rhs.append(C[j])
                            X=solve_system(rows,rhs,w+int(E));assert X is not None
                            T=[(a,b,c) for (a,b,_),c in zip(Y,X) if c]
                            for j in range(47):
                                if j in missing:continue
                                v=C[j]^(X[-1] if E else 0)^xor_words(X[i] for i,item in enumerate(Y) if (item[2]>>j)&1)
                                if v:T.append((A[j],B[j],v))
                            if E and X[-1]:T.append((A[47],B[47],X[-1]))
                            T=tuple(sorted(T));assert xor_words(rank1(*t,shape) for t in T)==goal
                            if T in seen:continue
                            seen.add(T);s=signature(T);ct[(len(T),s)]+=1
                            out.append({'terms_mod2':T,'rank_sum_signature':s,'relation':cir,'outside':w})
    X={'histogram':[(*k,n) for k,n in sorted(ct.items())],'candidates':out}
    (H/'global_pairspan_rank47_escape.json').write_text(json.dumps(X,separators=(',',':'))+'\n')
    print(X['histogram'],'total',len(out),flush=True)
if __name__=='__main__':main()
