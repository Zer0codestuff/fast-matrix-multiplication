"""Recompute exact Segre sections after HK11 middle-factor shears."""
import argparse,json
from fractions import Fraction
from pathlib import Path
import numpy as np
from fmm_involution_hk_segre import go_arrays
from fmm_involution_hk_segre_verify import verify_arrays

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--start',type=int,default=0);P.add_argument('--cases',type=int,default=100)
    P.add_argument('--input',default='C-FMM-73-HK-sheared-exact-seeds.json');a=P.parse_args()
    o=[]
    for i,r in enumerate(json.load(open(a.input))):
        if i<a.start:continue
        if i>=a.start+a.cases:break
        A,C=(np.array(r[k],dtype=int) for k in ('A','C'));Y=np.array([[Fraction(x) for x in q] for q in r['Y']],dtype=object)
        s=go_arrays(A,Y,C)
        try:
            v=verify_arrays(r['src'],A,Y,C,s)
            R=[(len(e['A']),len(e['C']),len(set(sum(e['basis_supports'],[])))) for e in v['rectangles']]
            print(i,r.get('shear',r.get('stage2')),R,flush=True)
            v.update(id=i,shear=r.get('shear',r.get('stage2')),classification='rectangles')
        except AssertionError as ex:
            v=dict(id=i,shear=r.get('shear',r.get('stage2')),src=r['src'],classification='needs analysis',reason=str(ex),charts=s)
            print(i,r.get('shear',r.get('stage2')),'needs exact split analysis',flush=True)
        o.append(v)
        Path(a.out).write_text(json.dumps(o,indent=2))
