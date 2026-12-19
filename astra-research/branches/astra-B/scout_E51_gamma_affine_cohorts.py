"""One exact affine evaluation per A form audits all Γ duplicate pivots together."""
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import permutations,combinations
from functools import cache
from pathlib import Path
import sys,json,time
from compile_E51_arithmetic import reverse_gap_formula,multishear
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion, drops,trace,N,E
from E37_odd_deleted_row_fill import tkey
from complete_fmm_crop import rows
from audit_E38_exact_pair_union import apply
HERE=Path(__file__).resolve().parent

def run(n,K):
    start=time.monotonic();d=n//2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,));M=raw_module(n,False)
    old=drops(d,(0,),True);_,proj,tagset,bad=multishear(n,K);T0,U0=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=proj);T1,U1=build_map(n,0,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=proj,row_ghost=True)
    tags=[(k,w,h)for f,T in trace(M,d)for k,w,h in T if (k,w,h)not in old];I={tkey(t):i for i,t in enumerate(tags)};a=2*d-len(K);assert T0.n==a*n and T1.n-T0.n==len(K)*n
    aux=reverse_gap_formula(T0,U0,I,K,d,True);A0=rows(T0);G=A0(U0[I['edge',(2,0),4]])
    input0=[0]*T0.n+[int(j in K) for h in K for j in range(n)]
    slope=list(map(F,T1.evaluate(input0,U1)))
    assert slope[I['edge',(2,0),4]]==slope[I['edge',(2,0),11]]==-1
    assert slope[I[tkey(('cube',(1,2,d-1),0))]]==1
    source_by=defaultdict(list);vectors={};E0=[x for x in range(d) if x not in K]
    for i,j in permutations(E0,2):
        P0=('edge',(i,j),4);P1=('edge',(i,j),11)
        if P0 not in I or P1 not in I or P0 in bad or P1 in bad:continue
        assert slope[I[P0]]==slope[I[P1]]==-1
        v=A0(U0[I[P0]]);assert v==A0(U0[I[P1]])
        q=tuple(sorted(v.items()));source_by[q].append((i,j));vectors[i,j]=q
    @cache
    def fn(i):
        if i<0:return -fn(-i)
        if not i:return T0.zero
        if i<=T0.n:return T0.atom(i-1)
        if i<=T1.n:return aux[i-T0.n-1]
        k,x,y=T1.code[i];return fn(x)+fn(y) if k=='A' else fn(x)*y
    update=defaultdict(list);gone=set();P=json.loads((E/'E38-odd-multishear-cubic-pair-identity.json').read_text())
    for J in combinations(K,3):
        cv=lambda t:tkey((t[0],tuple(J[x]for x in t[1]),t[2]))
        for U in P:
            h=I[cv(('cube',U['orientation'],1))];gone.add(h)
            for k,v in U['terms']:
                i=I[cv(k)]
                if i!=h:update[i].append((h,F(v)))
    for i,V in update.items():slope[i]+=sum(w*slope[j]for j,w in V)
    hits=defaultdict(list);checks=0;fixed=0
    @cache
    def base(i):return A0(fn(U1[i]).x)
    for i,dG in enumerate(slope):
        if not dG or i in gone or tags[i] in bad:continue
        a=dict(base(i))
        for j,w in update.get(i,()):apply(a,base(j),w)
        H=apply(dict(G),a,-1/dG);key=tuple(sorted(H.items()))
        if key in source_by:hits[key].append(i)
        checks+=1
    groups=[]
    init=len(hits[vectors[2,0]])
    for v,U in source_by.items():groups.append(dict(anchors=U,new_G_nnz=len(v),A_zero_rank_gauge_component=len(hits[v]),change_from_default=len(hits[v])-init,killed_tags=[tags[i] for i in hits[v]]))
    groups.sort(key=lambda t:(-t['A_zero_rank_gauge_component'],t['anchors']));data=dict(n=n,S=K,scope='same source gauge with arbitrary eligible Γ π edge, same cubic pivots and ghost affine structure; exact A-factor zero counts, fixed C mask excluded; not arbitrary local decompositions',gauges=len(vectors),distinct_gamma_forms=len(groups),exact_affine_A_checks=checks,default_count=init,maximum=groups[0]['A_zero_rank_gauge_component'],groups=groups,elapsed=time.monotonic()-start)
    (HERE/f'B-E51-GAMMA-AFFINE-COHORTS-n{n}-k{len(K)}.json').write_text(json.dumps(data,indent=2)+'\n');print({k:v for k,v in data.items() if k!='groups'},groups[:2],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
