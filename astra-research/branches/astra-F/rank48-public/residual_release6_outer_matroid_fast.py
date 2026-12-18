#!/usr/bin/env python3
'''Exterior matroid certificate for six-release exact saturation cases, with projected rank cuts and small SAT.'''
from residual_release4_outer_matroid_deficiency import spaces,T2
from residual_sat import CNF,Cadical195
from residual_structure import rank
from itertools import product
import sys,json,time,gzip
from pathlib import Path
from collections import Counter
D=Path(__file__).resolve().parent

def chk(E,cap,tag):
    ds=tuple(max(q[i] for q in E).bit_length() for i in range(3));rs=[spaces(d) for d in ds]
    dim=lambda U:len(U).bit_length()-1
    lb=[];bases=[]
    for i,d in enumerate(ds):
        p,q=(i+1)%3,(i+2)%3
        rr=[rank([T2((t[q] for t in E if t[p]>>j&1 and (t[i]&x).bit_count()%2)) for j in range(ds[p])]) for x in range(1<<d)]
        H={r:(sum(rr[j] for j in r)+(len(r)//2-1))//(len(r)//2) for r in rs[i] if len(r)>1}
        lb.append({U:max([0]+[v for S,v in H.items() if not any((x&y).bit_count()%2 for x,y in product(U,S))]) for U in rs[i]})
        B={}
        for U in rs[i]:
            X={0:0};K=[]
            for v in U+tuple(1<<j for j in range(d)):
                if v not in X:
                    j=len(K);K.append(v);X.update({u^v:w^(1<<j) for u,w in X.items()})
            assert len(K)==d;B[U]=X
        bases.append(B)
    bins=Counter();fail=[];proofs=[]
    full=0
    for U in product(*rs):
        dims=tuple(dim(x) for x in U);old=sum(any(v[i] not in U[i] for i in range(3)) for v in E)
        k=cap-1-sum(dims)-old
        if k<0:bins['dimension+old']+=1;continue
        if any(lb[i][U[i]]>k for i in range(3)):bins['contraction']+=1;continue
        T=[tuple(bases[i][U[i]][x] for i,x in enumerate(q)) for q in E]
        P=[p for p in product(*(range(d) for d in ds)) if any(x>=d for x,d in zip(p,dims))]
        Q=tuple(T2((a>>i&1)*(b>>j&1)*(c>>l&1) for a,b,c in T) for i,j,l in P)
        full+=1
        C=CNF();X=[[[C.new() for z in range(d)] for d in ds] for j in range(k)]
        for (i,j,l),v in zip(P,Q):
            C.assert_parity([C.AND(C.AND(a[i],b[j]),c[l]) for a,b,c in X],bool(v))
        S=Cadical195(bootstrap_with=C.clauses,with_proof=True);S.conf_budget(3000000);r=S.solve_limited()
        if r is False:
            bins['sat-unsat']+=1
            name=f'release6_outer_matroid_{tag}_{full}'
            L=D/'proofs';f=L/(name+'.cnf.gz');g=L/(name+'.drat.gz')
            cnf=('p cnf %s %s\n'%(C.n,len(C.clauses))+'\n'.join(' '.join(map(str,row+[0])) for row in C.clauses)+'\n').encode()
            pf=('\n'.join(S.get_proof() or [])+'\n').encode()
            f.write_bytes(gzip.compress(cnf,mtime=0));g.write_bytes(gzip.compress(pf,mtime=0));proofs.append([name,U,k])
        else:
            bins['sat-or-unknown']+=1;fail.append([U,k,r]);print('unclosed branch',tag,U,k,r,flush=True)
        S.delete()
    return {'cap':cap,'bins':dict(bins),'unclosed':fail,'proofs':proofs}

def main():
    n='4x4x4_48_201';J=json.loads((D/(n+'_frozen_anchor_peeling_upto6.json')).read_text());IX=dict(zip(J['frozen_ids'],J['label_triples']));O=json.loads((D/(n+'_release6_binary_orbits.json')).read_text())
    out=[];target=int(sys.argv[1]) if len(sys.argv)>1 else 12
    for j,r in enumerate(O):
        if sum(r['quotient_dims'])!=target:continue
        I=r['representative'];TX=[IX[i] for i in I];U=[sorted({q[i] for q in TX}) for i in range(3)]
        E=[tuple(1<<U[i].index(q[i]) for i in range(3)) for q in TX]
        assert any(all(rank([q[i] for q,m in zip(E,W) if m==i])==W.count(i) for i in range(3)) for W in product(range(3),repeat=6))
        ans=chk(E,target,str(j));out.append({'representative':I,'size':r['size'],'dims':r['quotient_dims'],'outer':E,**ans})
        print('release6',I,'orbit',r['size'],'outer dims',r['quotient_dims'],'target',target,'bins',ans['bins'],'unclosed',len(ans['unclosed']),flush=True)
    (D/(n+'_release6_outer_matroid_fast_'+str(target)+'.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
