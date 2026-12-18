"""Contrast E19 star relations with the scoped prior and E12–E16-inclusive closures."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from compare_six_cut_closure import rank
if __name__=='__main__':
 T=[(2*d-5,2*d-1,2*d) for d in range(13,33)];A=D.run(64,'Q/Z',True,True,T)
 for d in range(13,65):
    n=2*d
    for s,k in [((n-5,n,n),39*d+19),((n-6,n,n),44*d+34),((n-5,n-1,n),46*d+14),((n-7,n,n),46*d+73),((n-8,n,n),49*d+118)]:
        D.put('E12-E16-C17-prior-proven-Q',s,rank(d)-k)
 B=D.run(64,'Q/Z',True,True,T);out=[]
 for d,t in zip(range(13,33),T,strict=True):
    n='x'.join(map(str,t));p=A['result'][n]['rank'];pp=B['result'][n]['rank'];r=rank(d)-48*d-3
    out.append(dict(d=d,shape=n,prior=p,prior_including_proven=pp,bound=r,saves=p-r,saves_including_proven=pp-r))
 print([(r['d'],r['saves'],r['saves_including_proven']) for r in out if r['saves']>0],flush=True)
 (HERE/'marked-family-cap64.json').write_text(json.dumps(out,indent=2))
