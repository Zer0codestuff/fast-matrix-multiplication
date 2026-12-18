"""Compare all proven rectangular families on the full integer d=13..32 window."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from compare_six_cut_closure import rank

F=[('E12',(5,0,0),39,18),('E13-A0',(6,0,0),43,33),('E13-A2',(5,1,0),44,12),('E14-7',(7,0,0),46,73),('E14-8',(8,0,0),49,118)]
if __name__=='__main__':
 T=sorted({tuple(sorted(2*d-s for s in shape)) for d in range(13,33) for _,shape,_,_ in F});A=D.run(64,'Q/Z',True,True,T)
 out={}
 for name,shape,L,C in F:
    rows=[]
    for d in range(13,33):
        n='x'.join(map(str,sorted(2*d-s for s in shape)));prior=A['result'][n]['rank'];r=rank(d)-L*d-C
        rows.append(dict(d=d,shape=n,prior=prior,bound=r,saves=prior-r))
    out[name]=dict(rows=rows,wins=[r for r in rows if r['saves']>0],ties=[r for r in rows if r['saves']==0]);
    print(name,[(r['d'],r['saves']) for r in rows if r['saves']>0],flush=True)
 (HERE/'parametric-family-range-cap64.json').write_text(json.dumps(out,indent=2))
