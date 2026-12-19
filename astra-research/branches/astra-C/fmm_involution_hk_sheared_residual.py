"""Refine each survivor of the short-cut search; exact special-ratio replay."""
import argparse,glob,json
from fractions import Fraction
from pathlib import Path
import numpy as np
from fmm_involution_hk_circuit import all_circuits
from fmm_involution_hk_parametric import exclusions
from fmm_involution_hk_support import test_case

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    base=json.load(open('C-FMM-73-HK-sheared-exact-seeds.json'))
    out=[]
    for f in sorted(glob.glob('C-FMM-74-HK-sheared-mixed-*.json')):
        for r in json.load(open(f)):
            J=base[r['id']]
            A,Y,C=(np.array(J[k],dtype=int) for k in ('A','Y','C'))
            for v in r['data']:
                q=v['result']
                if q['generic']=='unsat' and not q['special_u']:continue
                for side,support,U,V,W,t in all_circuits(A,Y,C):
                    if v['side']!=side or tuple(v['support'])!=support:continue
                    fix=tuple(v['fix'])
                    K=exclusions(U,W,fix,support,side,10)
                    row=dict(id=r['id'],side=side,support=support,fix=fix,result=K,replayed=[])
                    for e in K['special_u']:
                        assert len(e)==2 and e[1]=='1'
                        p=-Fraction(e[0]); n,d=p.numerator,p.denominator
                        UU=U.copy();WW=W.copy()
                        i,j,k=support
                        if side=='X':WW[k]=d*W[i]+n*(W[k]-W[i])
                        else:UU[k]=d*U[i]+n*(U[k]-U[i])
                        M=test_case(UU,WW,fix,support,slopes=True)
                        row['replayed'].append(dict(ratio=str(p),status=M['status'],output=M))
                    out.append(row)
                    print(row['id'],row['fix'],K['generic'],[(v['ratio'],v['status']) for v in row['replayed']],flush=True)
                    Path(a.out).write_text(json.dumps(out,indent=2))
