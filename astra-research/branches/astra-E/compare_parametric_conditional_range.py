"""Range comparisons conditioning on adopted earlier symbolic families."""
from pathlib import Path
import sys,json
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from compare_six_cut_closure import rank
from compare_parametric_family_range import F
if __name__=='__main__':
 out={}
 for round,gs in enumerate((F[:1],F[1:3],F[3:])):
    T=sorted({tuple(sorted(2*d-s for s in shape)) for d in range(13,33) for _,shape,_,_ in gs});A=D.run(64,'Q/Z',True,True,T)
    for name,shape,L,C in gs:
        rows=[]
        for d in range(13,33):
            n='x'.join(map(str,sorted(2*d-s for s in shape)));prior=A['result'][n]['rank'];r=rank(d)-L*d-C
            rows.append(dict(d=d,shape=n,prior=prior,bound=r,saves=prior-r))
        out[name]=dict(rows=rows,wins=[r for r in rows if r['saves']>0],ties=[r for r in rows if r['saves']==0]);
        print(name,[(r['d'],r['saves']) for r in rows if r['saves']>0],flush=True)
    for d in range(13,65):
        for name,shape,L,C in gs:D.put(name+'-proven-Q',tuple(sorted(2*d-s for s in shape)),rank(d)-L*d-C)
 (HERE/'parametric-family-conditional-cap64.json').write_text(json.dumps(out,indent=2))
