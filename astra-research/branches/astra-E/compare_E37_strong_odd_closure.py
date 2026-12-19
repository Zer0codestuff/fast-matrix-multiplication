"""Closure after E35 defect completions with E34 odd square continuation already included."""
from collections import Counter
from math import log,comb
from time import perf_counter
from pathlib import Path
import sys,json
from audit_E20_propagation import HERE,D,seeds,allranks,NEW
from compare_E33_trace_rebate_closure import rank
from compare_odd_LITA_extension_closure import rankodd


def run(n):
    start=perf_counter();D.tables[NEW]=seeds(n)
    for d in range(13,max(64,(n+8)//2)+1):D.put('E32-Q-closed',(2*d-6,2*d-1,2*d),rank(d)-60*d-7)
    for x in range(33,n+4,2):D.put('E34-odd-uniform',(x,x,x),rankodd(x))
    A=allranks(n,True,True);base='E35-odd-defect-one-and-two-uniform';X={}
    for d in range(4,(n+3)//2+1):
        t=2*d+1;r=rankodd(t)
        X[t-1,t,t]=r-2*d*(d+1)-4*d-1;X[t-1,t-1,t]=r-4*d*(d+1)-6*d-2
    D.tables[base]=X;B=allranks(n,True,True);W=[];Z=[]
    for m in range(3,n+1):
        k=18*m*(m-1)+min(7*B[m,m,m],B[2*m,2*m,2*m] if 2*m<=n else 10**12);p=16*comb(m,3)
        if k<p:Z.append(dict(k=m,rebated=k,pinned=p,savings=p-k))
    for h,k in A.items():
        v=B[h];assert v<=k
        if v<k:W.append(dict(shape=h,prior=k,with_E35=v,savings=k-v,exact_E35_direct_seed=X.get(h),matches_direct=X.get(h)==v))
    W.sort(key=lambda t:(-t['savings'],t['shape']))
    exp=lambda h,v:3*log(v)/log(h[0]*h[1]*h[2]);before=min((exp(h,v),h,v) for h,v in A.items() if h[0]>1);after=min((exp(h,v),h,v) for h,v in B.items() if h[0]>1)
    Q=dict(cap=n,sources=sorted(x for x in D.tables if 'permissive' not in x),improved=len(W),direct=sum(r['matches_direct'] for r in W),top=W[:25],all=W,first_E33_fused_improvement=Z[:1],best_exponents=[before,after],seconds=perf_counter()-start)
    (HERE/f'E37-strong-odd-defect-QZ-closure-cap{n}.json').write_text(json.dumps(Q,indent=2)+'\n');print({k:v for k,v in Q.items() if k not in ('all','top')},flush=True);print('top 5',W[:5],flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
