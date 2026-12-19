"""Reprice fixed ragged grouping ledgers with the certified two-defect output-band lemma."""
from pathlib import Path
from math import comb
from collections import defaultdict, Counter
import json,time,sys
HERE=Path(__file__).resolve().parent
E=HERE.parent/'astra-E'

def e35_two(n):
    d=n//2
    return (2*n**3+21*n*n+28*n-33)//6-4*d*(d+1)-6*d-2

def rows(path):
    X=json.loads(path.read_text())
    return X.get('largest',X.get('wins',[]))

def run():
    t0=time.monotonic()
    P=json.loads((E/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json').read_text());S=P['sources']
    seen={};stat=[];b0=defaultdict(list);prior={}
    for name in ('F06-RAGGED-VS-PUBLISHED-HOMOGENEOUS-cap64-plus-F05.json','F03-OUTER-COMMON-GROUPING-cap64-mode1.json'):
        D=rows(E/name);N=[]
        for W in D:
            x=tuple(W['dims']);h0=tuple(sorted(x));prior[h0]=min(prior.get(h0,W['rank']),W['rank']);Q=S[W['outer_id']];shape=tuple(Q['shape']);m,r=zip(*(divmod(x_i,q)for x_i,q in zip(x,shape,strict=True)))
            masks=[(1<<l)-1 for l in r]
            E0=[tuple(m[k]+int(bool(V[k][0]&masks[k])and bool(V[k][1]&masks[k]))for k in range(3))for V in Q['masks']]
            group=[];old=W['rank']
            for j,g,K,r0 in W['groups']:
                a,b,c=j,(j+1)%3,(j+2)%3;z=tuple(sorted(K));n=z[-1];d=n//2
                if n%2==0 or z!=(n-1,n-1,n):continue
                if r0<e35_two(n):continue
                k=K.index(n)
                # The shared A covers both first two axes. Only its linked
                # B or C can exhibit a band missing the large physical row:
                # in B when big is inner, in C when big is output row.
                if k not in (a,b):continue
                absent=[u for u in g if E0[u][k]<n];w=sum(E0[u][c]for u in absent)
                if not w:continue
                delta=2*min(w,d)+int(w>=d)
                r=e35_two(n)-delta
                assert r0>=r
                group.append(dict(leg=2 if k==a else 1,coalition=g,native=K,shape_rotated_with_odd_row=(n,n-1,n-1),missing_width=w,base_e35=e35_two(n),new_leaf=r,saving=r0-r,missing_slots=absent))
            if group:
                z=old-sum(q['saving']for q in group)
                W0=dict(ordered_shape=x,shape=tuple(sorted(x)),source=Q['file'],rank_old=old,rank=z,saving=old-z,ledger=name,groups=group)
                N.append(W0);b0[W0['shape']].append(W0)
        stat.append(dict(ledger=name,rows=len(D),affected_plans=len(N),shapes=len({q['shape']for q in N})))
    p95=json.loads((HERE/'B-E51-COUPLED-AXCH-CLOSURE-cap64-wide-final.json').read_text())
    for _,h,old,new in p95['results']:
        h=tuple(h);prior[h]=min(prior.get(h,new),new)
    out=[]
    for h,W in b0.items():
        w=min(W,key=lambda z:z['rank'])
        r0=prior[h]
        if w['rank']<r0:out.append({**w,'best_recorded_prior':r0})
    O=sorted(out,key=lambda q:(q['rank']-q['best_recorded_prior'],q['shape']))
    doc=dict(scopes=stat,unique_affected_shapes=len(b0),strict_against_best_recorded=len(O),improvements=O,secs=time.monotonic()-t0,scope='all recorded plans in both ledgers and recent E51 rank wins form reference minima. Only affected plans are repriced, not rematched; not an unrestricted new rank record. Witness leaves require independent physical check if cited as an actual artifact.')
    (HERE/'B-E35-RAGGED-BAND-LIFT-CAP64.json').write_text(json.dumps(doc,indent=2)+'\n');print({k:v if k!='improvements'else v[:8]for k,v in doc.items()},flush=True)
if __name__=='__main__':run()
