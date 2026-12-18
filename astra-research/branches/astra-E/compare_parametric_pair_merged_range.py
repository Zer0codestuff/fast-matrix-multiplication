"""Compare E16 growth merges against both original and adopted families."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from compare_six_cut_closure import rank

F=[('E16-A0',(6,0,0),44,34),('E16-A2',(5,1,0),46,14)]
if __name__=='__main__':
 T=sorted({tuple(sorted(2*d-s for s in shape)) for d in range(13,33) for _,shape,_,_ in F});A=D.run(64,'Q/Z',True,True,T)
 for d in range(13,65):
    n=2*d
    for s,k in [((n-5,n,n),39*d+19),((n-6,n,n),43*d+34),((n-5,n-1,n),44*d+20),((n-7,n,n),46*d+73),((n-8,n,n),49*d+118)]:
        D.put('E12-E14-C17-prior-proven-Q',s,rank(d)-k)
 B=D.run(64,'Q/Z',True,True,T);out={}
 for name,shape,L,C in F:
    rows=[]
    for d in range(13,33):
        n='x'.join(map(str,sorted(2*d-s for s in shape)));p=A['result'][n]['rank'];pp=B['result'][n]['rank'];r=rank(d)-L*d-C
        rows.append(dict(d=d,shape=n,prior=p,prior_including_proven=pp,bound=r,saves=p-r,saves_including_proven=pp-r))
    out[name]=dict(rows=rows,wins=[r for r in rows if r['saves']>0],wins_including_proven=[r for r in rows if r['saves_including_proven']>0]);
    print(name,[(r['d'],r['saves'],r['saves_including_proven']) for r in rows if r['saves']>0],flush=True)
 (HERE/'parametric-pair-merged-range-cap64.json').write_text(json.dumps(out,indent=2))
