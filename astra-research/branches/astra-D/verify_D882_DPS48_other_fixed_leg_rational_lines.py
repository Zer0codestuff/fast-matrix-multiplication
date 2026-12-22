#!/usr/bin/env python3
"""Try exact resummation along primitive tangent directions of alternate fixed-leg charts."""
from pathlib import Path
from math import lcm
import numpy as np,json,hashlib
from verify_D878_DPS48_other_fixed_leg_tangents import matrices
from verify_D873_DPS48_full_tangent import raw
from verify_D881_DPS48_other_fixed_leg_rational_surfaces import fit,proof,mons

def main():
    T,ds,_=raw();max_order=8
    for axis in (0,1):
        key='UVW'[axis];j=json.loads(Path('verify-D879-DPS48-fixed-'+key+'-jets.json').read_text())
        order,(U,V,W),_,_=matrices(T,axis)
        S={(0,0):(np.column_stack((U,V)),1)}
        for e,d,b in j['jet']:
            z=np.zeros(1536,np.int64)
            for i,v in b:z[i]=v
            S[tuple(e)]=(z.reshape(48,32),d)
        boxes=[]
        for a,b in [(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1),(1,-2),(3,1),(1,3)]:
            R={}
            for n in range(max_order+1):
                d=lcm(*(S[k,n-k][1]for k in range(n+1)))
                z=sum((a**k*b**(n-k)*(d//S[k,n-k][1])*S[k,n-k][0]for k in range(n+1)))
                R[n,0]=(z,d)
            done=False
            for d,e in [(1,1),(1,2),(2,2),(2,3),(3,2),(3,3),(3,4),(4,4),(4,5)]:
                h=fit(R,d,e,max_order)
                if h is None:continue
                out=proof(R,h,d,e,W)
                if out is None:continue
                out.update(direction=[a,b],axis_fixed=key,working_order=order,denominator_bound=d,numerator_bound=e)
                boxes.append(out)
                print(key,[a,b],out['denominator'],d,e,'exact',flush=True)
                done=True;break
            if not done: print(key,[a,b],'none',flush=True)
        s=json.dumps(boxes,indent=2)+'\n';Path('verify-D882-DPS48-fixed-'+key+'-rational-lines.json').write_text(s)
        print(hashlib.sha256(s.encode()).hexdigest(),key,len(boxes),flush=True)
if __name__=='__main__':main()
