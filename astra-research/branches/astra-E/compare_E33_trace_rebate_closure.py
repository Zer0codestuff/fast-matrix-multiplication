"""Compare pure-bulk and whole-format E33 substitutions within named exact closure."""
from collections import Counter
from pathlib import Path
from time import perf_counter
from math import comb
import json,sys
from audit_E20_propagation import HERE,D,seeds,allranks,NEW

def rank(d):return (8*d**3+36*d**2+34*d+12)//3

def run(n):
    start=perf_counter();D.tables[NEW]=seeds(n)
    for d in range(13,max(64,(n+8)//2)+1):D.put('E32-Q-closed',(2*d-6,2*d-1,2*d),rank(d)-60*d-7)
    R=allranks(n,True,True);T=[];impr=[];whole=[]
    for m in range(3,n+1):
        q=R[m,m,m];fused=R[2*m,2*m,2*m] if 2*m<=n else None;trace=min(7*q,fused) if fused is not None else 7*q;k=trace+18*m*(m-1);b=16*comb(m,3);T.append(dict(m=m,R_m=q,R_2m=fused,fused_trace_upper=trace,pinned=b,nonlocal_upper=k,improvement=b-k));
        if m>=7 and 2*(m+6)<=n:
            h=(2*m+6,2*m+11,2*m+12);v=trace+86*m*m+360*m+713;whole.append(dict(m=m,shape=h,prior=R[h],upper=v,improvement=R[h]-v))
    out=dict(cap=n,sources=sorted(x for x in D.tables if 'permissive' not in x),first_bulk_winner=next((x for x in T if x['improvement']>0),None),all_bulk=T,whole_improvements=[x for x in whole if x['improvement']>0],whole_examples=sorted(whole,key=lambda x:-x['improvement'])[:10],elapsed_seconds=perf_counter()-start)
    (HERE/f'E33-trace-rebate-fused-closure-cap{n}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v for k,v in out.items() if k not in ('all_bulk','whole_examples')},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
