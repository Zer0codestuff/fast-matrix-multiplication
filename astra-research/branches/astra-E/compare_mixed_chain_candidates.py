"""Scope check for candidate mixed chains; positive values still require symbolic verification."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from compare_six_cut_closure import rank

F=[('A0→axis1',(6,1,0),50,22,'from0-stage7',3),('A2→axis1',(5,1,1),49,10,'from4-stage7',5),('A2→axis2',(5,2,0),47,23,'from4-stage7',8),
   ('A2→A0→A1',(7,1,0),51,66,'from4-stage8',0),('A2→A0→axis1',(6,1,1),55,15,'from4-stage8',3),('A2→A0→axis2',(6,2,0),52,31,'from4-stage8',10)]
if __name__=='__main__':
 for d in range(13,65):
    n=2*d
    for s,k in [((n-5,n,n),39*d+18),((n-6,n,n),43*d+33),((n-5,n-1,n),44*d+12),((n-7,n,n),46*d+73),((n-8,n,n),49*d+118)]:
        D.put('E12-E14-prior-proven-Q',s,rank(d)-k)
 T=sorted({tuple(sorted(2*d-s for s in shape)) for d in range(13,33) for _,shape,_,_,_,_ in F});A=D.run(64,'Q/Z',True,True,T);out={}
 for name,shape,L,C,src,index in F:
    rows=[]
    for d in range(13,33):
        n='x'.join(map(str,sorted(2*d-s for s in shape)));prior=A['result'][n]['rank'];r=rank(d)-L*d-C
        rows.append(dict(d=d,shape=n,prior=prior,bound=r,saves=prior-r))
    out[name]=dict(source=src,index=index,rows=rows,wins=[r for r in rows if r['saves']>0],ties=[r for r in rows if r['saves']==0]);
    print(name,[(r['d'],r['saves']) for r in rows if r['saves']>0],flush=True)
 (HERE/'mixed-chain-candidates-cap64.json').write_text(json.dumps(out,indent=2))
