"""Break Laderman's V4 to a single internal involution; exact anchor + rank22 pilots."""
import argparse,json
from pathlib import Path
from itertools import product
import numpy as np
from fmm_laderman_internal import autos,adj,det,orbits
from fmm_v4_laderman_search import Model

def internal_rows():
    T,G=autos()
    rows=list(G.keys())
    perm=rows[1];mats=G[perm]
    E=np.eye(3,dtype=np.int64)
    bases=[];chars=[]
    for M in mats:
        if np.array_equal(M,E):
            U=E.copy()
        else:
            a,b=[i for i in range(3) if M[i,i]==0];c=3-a-b
            U=np.stack((2*E[c],E[a]+E[b],E[a]-E[b]))
        Ui=adj(U);d=det(U)
        J=U@M@Ui//d
        assert np.array_equal(J,np.diag(np.diag(J)))
        chars.append((np.diag(J)<0).astype(np.int64))
        bases.append((U,Ui,d))
    Gs=np.array([(chars[f][:,None]^chars[(f+1)%3][None,:]).ravel() for f in range(3)])
    specs=[]
    for O in orbits(perm):
        i=O[0]; Vs=[]
        for f in range(3):
            a,Ai,da=bases[f];b,Bi,db=bases[(f+1)%3]
            Vs.append(((a@T[i,f]@Bi)/db).ravel())
        V=np.array(Vs,float)
        if len(O)==1:
            onset=[np.flatnonzero(V[f])[0] for f in range(3)]
            mask=(Gs==np.array([Gs[f,i] for f,i in enumerate(onset)])[:,None])
            assert not V[~mask].any()
        else:mask=np.ones((3,9),bool)
        specs.append((O,[],V,mask))
    equations=[p for p in product(range(9),repeat=3) if Gs[0,p[0]]^Gs[1,p[1]]^Gs[2,p[2]]==0]
    target=[int(a%3==b//3 and b%3==c//3 and c%3==a//3) for a,b,c in equations]
    return specs,np.array(equations).T,np.array(target,float)

def run(args):
    O,eq,E=internal_rows()
    Full=Model(O,eq,E);assert np.max(np.abs(Full.f(Full.U0)))<1e-12
    print('exact_anchor',len(eq.T),sum(Full.sizes),[o[0][0]+1 for o in O if len(o[0])==1],flush=True)
    records=[];best=1e20;P=Path(args.out)
    rng=np.random.default_rng(args.seed)
    for gone,spec in enumerate(O):
     if len(spec[0])!=1:continue
     rows=[o for j,o in enumerate(O) if j!=gone]
     M=Model(rows,eq,E); assert M.rank==22
     dropped=M.f(M.U0)
     H=M.jac(M.U0)
     uu,sv,vv=np.linalg.svd(H,full_matrices=True)
     nz=int((sv>1e-10).sum()); null=vv[nz:].T
     print('dropped',spec[0][0]+1,'gradient',np.linalg.norm(H.T@dropped),'null',null.shape[1],flush=True)
     for t in range(args.restarts):
      u=M.U0.copy()
      r=t%6
      if t>=1:
        if r in (1,2,3):
            v=null@rng.standard_normal(null.shape[1]);v*= [.22,.6,1.4][r-1]*np.sqrt(len(u))/np.linalg.norm(v)
        elif r in (4,5):v=rng.standard_normal(len(u))*[.35,.8][r-4]
        else:
            v=rng.standard_normal(len(u))*1.35
        u+=v
      R=M.refine(u,E,args.gn);X=M.normalized(R.x)
      val=float(np.linalg.norm(M.f(X))); row=dict(dropped=spec[0][0]+1,restart=t,error=val,max=float(np.max(np.abs(X))))
      print(row,flush=True)
      records.append(row)
      if val<best:
          best=val
          np.savez_compressed(P.with_suffix('.best.npz'), u=X,mask=M.mask,eq=eq,E=E,error=val)
      P.write_text(json.dumps(dict(records=records,best=best,exact=False),indent=2))
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--seed',type=int,default=651);p.add_argument('--restarts',type=int,default=12)
    p.add_argument('--gn',type=int,default=450)
    p.add_argument('--out',required=True)
    run(p.parse_args())
