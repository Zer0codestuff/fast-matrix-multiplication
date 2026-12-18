"""Closure of the established (verified-only or uniform) odd-LITA extension."""
from collections import Counter
from pathlib import Path
from time import perf_counter
from math import comb
import json,sys
from audit_E20_propagation import HERE,D,seeds,allranks,NEW
from compare_E33_trace_rebate_closure import rank


def rankodd(n):
    m=(n-3)//2
    return 16*comb(m,3)+68*comb(m,2)+98*m+49

def go(n,verified):
    start=perf_counter();D.tables[NEW]=seeds(n)
    for d in range(13,max(64,(n+8)//2)+1):D.put('E32-Q-closed',(2*d-6,2*d-1,2*d),rank(d)-60*d-7)
    A=allranks(n,True,True);mode='verified' if verified else 'uniform';src=f'E34-odd-LITA-{mode}'
    key=[33,47,49] if verified else list(range(33,n+4,2))
    for d in key:D.put(src,(d,d,d),rankodd(d))
    B=allranks(n,True,True);Y=[];T={};W=[]
    for s,a in A.items():
        b=B[s]
        if a>b:Y.append(dict(shape=s,prior=a,new=b,savings=a-b,is_direct=s[0]==s[-1] and s[0] in key and b==rankodd(s[0])))
    Y.sort(key=lambda t:(-t['savings'],t['shape']))
    for j in range(3,n+1):
        q=B[j,j,j];zz=B[2*j,2*j,2*j] if 2*j<=n else None;u=min(7*q,zz) if zz is not None else 7*q;k=u+18*j*(j-1);b=16*comb(j,3)
        if k<b:W.append(dict(m=j,source_inner_square=q,fused_trace_upper=u,bulk_upper=k,pinned=b,saving=b-k))
        if j>=7 and 2*j+12<=n:
            h=(2*j+6,2*j+11,2*j+12);v=u+86*j*j+360*j+713
            if v<B[h]:T[h]=dict(prior=B[h],new=v)
    out=dict(cap=n,seeds=key,comparison_table='strict pinned Q/Z + E20/E32; odd-LITA upper input guard extension only',closures_improved=len(Y),direct_improved=sum(x['is_direct'] for x in Y),top=Y[:100],all=Y,
      first_bulk_winner=W[0] if W else None,whole_rebate_upgrades=[(h,J) for h,J in T.items()],runtime_seconds=perf_counter()-start)
    (HERE/f'E34-odd-LITA-{mode}-closure-cap{n}.json').write_text(json.dumps(out,indent=2)+'\n')
    print({k:v for k,v in out.items() if k not in ('top','all')},flush=True)
if __name__=='__main__':go(int(sys.argv[1]),sys.argv[2]=='verified' if len(sys.argv)>2 else True)
