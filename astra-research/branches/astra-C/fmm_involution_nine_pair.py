"""Laderman homotopy seeds for the one-involution signature 9 pairs + 4 fixed."""
import argparse,json
from itertools import product
from pathlib import Path
import numpy as np
from fmm_v4_laderman_search import Model
from fmm_involution_laderman_search import internal_rows
from fmm_involution_hk_circuit import GX,HX,GY,HY,GZ,HZ

def seeds():
    O,eq,E=internal_rows()
    Full=Model(O,eq,E)
    assert np.max(np.abs(Full.f(Full.U0)))<1e-12
    specs=[]
    for pos,(I,t,V,M) in enumerate(O):
        if len(I)!=2:continue
        for g in product(range(2),repeat=3):
            if sum(g)%2:continue
            mask=np.zeros((3,9),dtype=bool)
            for i,(a,b) in enumerate(((GX,HX),(GY,HY),(GZ,HZ))):mask[i,(a,b)[g[i]]]=True
            rows=O.copy();rows[pos]=([I[0]],[],V*mask*2**(1/3),mask)
            model=Model(rows,eq,E)
            assert model.rank==22
            r=model.f(model.U0)
            specs.append((float(np.linalg.norm(r)),I,g,model,r))
    return eq,E,sorted(specs,key=lambda x:x[0])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--cases',type=int,default=10)
    p.add_argument('--seed',type=int,default=991);p.add_argument('--steps',type=int,default=5)
    p.add_argument('--restarts',type=int,default=2);p.add_argument('--nfev',type=int,default=110);a=p.parse_args()
    eq,E,B=seeds();R=np.random.default_rng(a.seed);P=Path(a.out);o=[];best=float('inf')
    for s,(dr,I,g,M,d) in enumerate(B[:a.cases]):
        for j in range(a.restarts):
            u=M.U0.copy()
            if j:u+=R.normal(scale=.25,size=len(u))
            for t in np.linspace(0,1,a.steps+1)[1:]:
                Et=E+(1-t)*d
                res=M.refine(u,Et,a.nfev)
                u=M.normalized(res.x)
            val=float(np.linalg.norm(M.f(u)))
            v=np.zeros_like(M.mask,dtype=float);v[M.mask]=u
            row=dict(i=I,grade=g,start=j,dropped_projection=dr,error=val,max=float(np.max(np.abs(u))),largest_orbit_product=float(np.max(np.prod(np.linalg.norm(v,axis=2),axis=1))))
            o.append(row);print(row,flush=True)
            if val<best:
                best=val
                np.savez_compressed(P.with_suffix('.best.npz'),u=u,mask=M.mask,eq=eq,E=E,error=val,signature=[9,4],orbit_sizes=M.sizes)
            P.write_text(json.dumps(dict(records=o,best=best,exact=False),indent=2))
