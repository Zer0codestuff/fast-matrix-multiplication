"""Refine a saved one-involution seed and track gauge-normalized divergence."""
import argparse,json
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_v4_laderman_search import Model

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('input');P.add_argument('--out',required=True)
    P.add_argument('--nfev',type=int,default=300);P.add_argument('--blocks',type=int,default=5)
    P.add_argument('--ridge',type=float,default=0);a=P.parse_args()
    Q=np.load(a.input);u=Q['u'].copy();mask,eq,E=Q['mask'],Q['eq'],Q['E']
    sizes=Q['orbit_sizes'].tolist() if 'orbit_sizes' in Q else [2 if v.all() else 1 for v in mask]
    rows=[(list(range(s)),[],np.zeros((3,9)),m) for s,m in zip(sizes,mask)];M=Model(rows,eq,E)
    F=Path(a.out);o=[];R=np.sqrt(a.ridge)
    for i in range(a.blocks):
        if not R:v=M.refine(u,E,a.nfev)
        else:
            def fun(z):return np.hstack((M.f(z),R*z))
            def jac(z):return np.vstack((M.jac(z),R*np.eye(len(z))))
            v=least_squares(fun,u,jac=jac,max_nfev=a.nfev,ftol=1e-13,gtol=1e-12,xtol=1e-13)
        u=M.normalized(v.x)
        U=np.zeros_like(mask,dtype=float);U[mask]=u
        err=float(np.linalg.norm(M.f(u)))
        rec=dict(iteration=i,nfev=v.nfev,residual=err,max=float(np.max(np.abs(u))),largest_orbit_product=float(np.max(np.prod(np.linalg.norm(U,axis=2),axis=1))),exact=False)
        o.append(rec);print(rec,flush=True)
        F.write_text(json.dumps(o,indent=2));np.savez_compressed(F.with_suffix('.latest.npz'),u=u,mask=mask,eq=eq,E=E,error=err,orbit_sizes=sizes)
