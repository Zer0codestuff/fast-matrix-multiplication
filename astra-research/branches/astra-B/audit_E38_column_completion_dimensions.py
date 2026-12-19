"""Compare safe free C-column fills with the known E38 free A-row dimensions."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import combinations
from functools import cache
from pathlib import Path
import sys,json,time
from E37_odd_deleted_row_fill import predicted_multi
from compile_E35_odd_steiner import build_map, raw_module, rebase, explicit_completion,drops,trace,System,HERE
from audit_E38_exact_pair_union import apply

def run(n,K):
    start=time.monotonic();d=n//2;P,Q=rebase(n);Fill,S=explicit_completion(n,(0,1));M=raw_module(n,False)
    meta,projection,bad=predicted_multi(n,K,False);old=drops(d,(0,1),True);tags=[(k,w,h) for f,T in trace(M,d) for (k,w,h) in T if (k,w,h) not in old];I={t:i for i,t in enumerate(tags)}
    C,U=build_map(n,2,S,Fill,P,Q,True,True,old,tuned=True,external=True,project=projection,column_ghost=tuple(d+x for x in K));a,b,c=meta['after'];X=a*c
    @cache
    def df(i):
        if i<0:return {p:-v for p,v in df(-i).items()}
        if i<=X:return {}
        if i<=C.n:return {i-X-1:F(1)}
        k,x,y=C.code[i]
        if k=='S':return {j:v*y for j,v in df(x).items()}
        return apply(dict(df(x)),df(y),F(1))
    V=[df(i) for i in U];res=[]
    for lev in range(1,len(K)+1):
        for H in combinations(K,lev):
            activate=set(K.index(k) for k in H);rows=[{k:w for k,w in H0.items() if k//c in activate} for H0 in V]
            protect=[I[t] for t,v in bad.items() if 2 in v and 0 not in v]
            # Keep all old shared zeros too: this allows independent A fills on
            # the disjoint set of rows without relying on hidden cross-cancel.
            shared=[I[t] for t,v in bad.items() if 2 in v and 0 in v]
            D=System()
            for i in protect:D.add(rows[i],{},i)
            r0=len(D.R)
            for i in shared:D.add(rows[i],{},i)
            r1=len(D.R)
            can=[i for i,t in enumerate(tags) if t not in bad and rows[i]];q0=[]
            for i in sorted(can,key=lambda j:(len(rows[j]),tags[j][0] not in ('vert','boundary','edge'),j)):
                x,_=D.add(rows[i],{i:F(1)},i)
                if x>0:q0.append(tags[i])
                if len(D.R)==lev*c:break
            rec=dict(selected_C_columns=H,variables=lev*c,protected_rank=r0,protected_plus_shared_rank=r1,max_new_independent_additional=len(q0),same_allocation_A_independent_advantage=lev*d-len(q0),some_pivots=q0)
            res.append(rec);print({k:v for k,v in rec.items() if k!='some_pivots'},flush=True)
    (HERE/f'E38-C-COLUMN-DIMENSIONS-n{n}-k{len(K)}.json').write_text(json.dumps(dict(n=n,shape=meta['after'],K=K,scope='C=A-copy-compatible signed fill; keep all old C-zero terms; effective maximum independent eliminations only.',cases=res,seconds=time.monotonic()-start),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),tuple(map(int,sys.argv[2].split(','))))
