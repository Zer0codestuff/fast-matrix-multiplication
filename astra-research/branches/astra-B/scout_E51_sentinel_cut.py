"""Scout the final ordinary sentinel deletion after the E51 two-exterior chart."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import sys,json,time
from compile_E35_odd_steiner import build_map,rebase,explicit_completion,drops,trace,raw_module,N,System,E
from complete_fmm_crop import rows
from audit_E38_exact_pair_union import apply
from E37_odd_deleted_row_fill import tkey
HERE=Path(__file__).resolve().parent

def run(n,max_sets=4):
    start=time.monotonic();d=n//2;L=d-1;K=tuple(range(1,d));P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False)
    old=drops(d,(0,),True)
    for k in (4,11):old.remove(('edge',(2,3),k));old.add(('edge',(L,0),k))
    tags=[(k,w,h)for f,T in trace(M,d)for k,w,h in T if(k,w,h)not in old];I={tkey(t):i for i,t in enumerate(tags)};a=2*d-len(K);proj=(0,d,tuple(d+j for j in K));axes=tuple(range(d));stock=(n,0,S,Fill,P,Q,True,True,old)
    TC,UC,PC=build_map(n,2,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=proj,metadata_K=axes);RC=rows(TC)
    balance={i:[] for i in K}
    for j in K:
        for i in axes:
            if i==j:continue
            pairs=[(u,v) for u,v in ((0,1),(2,3)) if not RC((N(TC,PC[u,i,j])+N(TC,PC[v,i,j])).x)]
            if len(pairs)==2:balance[j].append(i)
    print('balance C', {j:len(B)for j,B in balance.items()},flush=True)
    Cgood=tuple(j for j,V in balance.items() if len(V)==d-1);deadC={i for i,w in enumerate(UC) if not RC(w)}
    T0,U0,P0=build_map(*stock,tuned=True,external=True,project=proj,gamma_anchor=(L,0),metadata_K=axes)
    T1,U1,P1=build_map(*stock,tuned=True,external=True,project=proj,gamma_anchor=(L,0),row_ghost=True,metadata_K=axes);R0=rows(T0);nr=T1.n-T0.n;assert nr==len(K)*n
    @cache
    def df(i):
        if i<0:return {p:-v for p,v in df(-i).items()}
        if i<=T0.n:return {}
        if i<=T1.n:return {i-T0.n-1:F(1)}
        k,x,y=T1.code[i]
        if k=='S':return {j:v*y for j,v in df(x).items()}
        return apply(dict(df(x)),df(y),F(1))
    gamma0=df(U1[I['edge',(L,0),4]]) if ('edge',(L,0),4) in I else {}
    H=defaultdict(list);fixed=set()
    for i,(tag,u0,u1) in enumerate(zip(tags,U0,U1,strict=True)):
        if i in deadC:continue
        L0=df(u1);B0=R0(u0)
        if not L0:
            if not B0:fixed.add(i)
            continue
        q=L0[min(L0)];H[tuple((a,v/q)for a,v in sorted(L0.items())),tuple((a,-v/q)for a,v in sorted(B0.items()))].append(i)
    G=[(dict(L0),dict(B0),V)for (L0,B0),V in H.items()];gi={i:k for k,(_,_,V) in enumerate(G)for i in V}
    rank=Counter(len(V)for _,_,V in G);print('full ghost variables',nr,'groups',len(G),'weights',rank,'fixed A',len(fixed),'C zeros',len(deadC),flush=True)
    pure=set()
    if len(Cgood)>=3:
        U=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text())
        for W in combinations(Cgood,3):
            for T in U:
                for (k,F0,z),q in T['terms']:
                    j=I.get(tkey((k,tuple(W[i]for i in F0),z)))
                    if j is not None:pure.add(j)
    forbidden={a for a,(_,_,V) in enumerate(G)if set(V)&pure};base=System()
    for i,(L0,B0,V) in enumerate(G):
        if not B0 and i not in forbidden:assert base.add(L0,{},i)[0]>=0
    groups=[i for i,(_,B0,V) in enumerate(G)if i not in forbidden and B0]
    # Prefer doubled outgoing high and both useful exterior π groups; independently test width-first for alternative charts.
    typ=lambda a:min((0 if tags[i][0]=='edge' and tags[i][2]==0 and tags[i][1][0] in K else 1 if tags[i][0]=='edge' and tags[i][2] in (4,11) else 2) for i in G[a][2])
    menus=[sorted(groups,key=lambda a:(-len(G[a][2]),typ(a),len(G[a][0]),a)),sorted(groups,key=lambda a:(typ(a),-len(G[a][2]),len(G[a][0]),a)),sorted(groups,key=lambda a:(-len(G[a][2]),len(G[a][1]),len(G[a][0]),a)),sorted(groups,key=lambda a:(-len(G[a][2]),len(G[a][0]),a))]
    out=[];best=None
    for j,P0 in enumerate(menus[:max_sets]):
        B=base.copy();keep=[]
        for i in P0:
            X,Y,V=G[i];z,_=B.add(X,Y,i)
            if z>0:keep.append(i)
            if len(B.R)==nr:break
        if len(B.R)<nr:
            print('not full',j,len(B.R),flush=True);continue
        U=B.solution(nr);Z=set(fixed)
        for X,Y,V in G:
            W=dict(Y)
            for h,c in X.items():apply(W,U[h],-c)
            if not W:Z.update(V)
        cleanC=len(pure&Z)==0;r=len(tags)-len(deadC)-len(Z)-(2*comb(len(Cgood),3)if cleanC else 0)
        rec=dict(menu=j,known_zero=len(Z),pure_clashes=len(pure&Z),rank=r,selected_groups=[[(tags[i])for i in G[k][2]]for k in keep]);out.append(rec);print({k:v for k,v in rec.items()if k!='selected_groups'},'seconds',time.monotonic()-start,flush=True)
        if best is None or r<best['rank']:
            best={**rec,'fill':[[[i,str(v)]for i,v in sorted(q.items())]for q in U], 'zero_tags':[tags[i]for i in sorted(Z)]}
    report=dict(n=n,K=K,C_balance=balance,C_good=Cgood,dead_C=len(deadC),old_zero=len(old),raw=len(tags),status='exact affine classification of this sentinel row layout; not audited as a Brent full certificate until emitted',gamma_derivative=gamma0,alternatives=out,best=best,elapsed=time.monotonic()-start)
    (HERE/f'B-E51-SENTINEL-CUT-n{n}.json').write_text(json.dumps(report,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 4)
