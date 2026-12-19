"""Exact mixed dual exclusions for middle-sheared HK11 seeds."""
import argparse,json
from itertools import combinations
from pathlib import Path
import numpy as np
from fmm_involution_hk_circuit import all_circuits
from fmm_involution_hk_parametric import exclusions
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--start',type=int,default=0);P.add_argument('--cases',type=int,default=100)
    P.add_argument('--input',default='C-FMM-73-HK-sheared-exact-seeds.json');P.add_argument('--limit',type=int,default=4);a=P.parse_args()
    o=[]
    for i,r in enumerate(json.load(open(a.input))):
        if i<a.start:continue
        if i>=a.start+a.cases:break
        A,Y,C=(np.array(r[k],dtype=int) for k in ('A','Y','C'))
        R=[]
        for side,support,U,V,W,t in all_circuits(A,Y,C):
            assert [int(t[k]) for k in support]==[1,1,-1]
            for fix in combinations([i for i in range(12) if i not in support],2):
                res=exclusions(U,W,fix,support,side,a.limit)
                R.append(dict(side=side,support=support,fix=fix,result=res))
        q=dict(id=i,shear=r['shear'],src=r['src'],cases=len(R),closed=sum(x['result']['generic']=='unsat' and not x['result']['special_u'] for x in R),data=R)
        o.append(q);print(i,q['cases'],q['closed'],flush=True)
        Path(a.out).write_text(json.dumps(o,indent=2))
