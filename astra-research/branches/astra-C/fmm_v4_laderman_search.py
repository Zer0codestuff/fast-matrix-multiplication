"""Exact Laderman calibration, continuation of Klein-equivariant rank-22 candidates."""
import argparse,json,math
from pathlib import Path
import numpy as np
from scipy.optimize import least_squares
from fmm_laderman_internal import autos, adj, det

def eig_seeds():
    T,G=autos()
    rows=list(G.keys()); mats=[G[p] for p in rows]
    g1,g2=mats[1:3]
    assert len(rows)==4
    bases=[]
    for j in range(3):
        M=g1[j] if not np.array_equal(g1[j],np.eye(3)) else g2[j]
        ix=[i for i in range(3) if M[i,i]==0]
        if len(ix)!=2:raise ArithmeticError("expected swap")
        a,b=ix;c=3-a-b
        E=np.eye(3,dtype=np.int64)
        U=np.stack((2*E[c],E[a]+E[b],E[a]-E[b]))
        Ui=adj(U)
        bases.append((U,Ui,det(U)))
    weights=[]; repchars=[]
    for j,(U,Ui,d) in enumerate(bases):
        chi=[]
        for i in range(3):
            block=U@mats[i+1][j]@Ui
            block=block//d
            assert np.array_equal(block,np.diag(np.diag(block)))
            chi.append((np.diag(block)<0).astype(np.int64))
        repchars.append(np.vstack(([0]*3,*chi)))
        weights.append(chi)
    orbits=[];seen=set()
    rows_spec=[]
    for j in range(len(T)):
        if j in seen:continue
        s=sorted({g[j] for g in rows});seen.update(s)
        stabil=[i for i,g in enumerate(rows) if g[j]==j]
        Vs=[];Ms=[]
        for f in range(3):
            a,Ai,da=bases[f];b,Bi,db=bases[(f+1)%3]
            v=(a@T[j,f]@Bi)/db
            var=np.flatnonzero(v)[0]
            ei,ej=divmod(var,3)
            mask=np.ones((3,3),dtype=bool)
            for i in stabil:
                wa=repchars[f][i]; wb=repchars[(f+1)%3][i]
                chars=wa[:,None]^wb[None,:]
                mask&=chars==chars[ei,ej]
            assert not v[~mask].any()
            Vs.append(v.ravel());Ms.append(mask.ravel())
        rows_spec.append((s,stabil,np.array(Vs),np.array(Ms)))
    eq=[]
    E=[]
    for a in range(9):
      for b in range(9):
        for c in range(9):
          I=(a,b,c)
          gi=np.array([repchars[f][:,t//3]^repchars[(f+1)%3][:,t%3] for f,t in enumerate(I)])
          if np.any(np.bitwise_xor.reduce(gi,axis=0)):continue
          eq.append(I)
          E.append(int(a%3==b//3 and b%3==c//3 and c%3==a//3))
    return rows_spec,np.array(eq,dtype=np.int64).T,np.array(E,dtype=float)

class Model:
    def __init__(self,rows,eq,E):
        self.rows=rows; self.eq=eq;self.E=E
        Z=np.array([v.copy() for s,h,v,m in rows])
        self.rank=sum(len(s) for s,h,v,m in rows)
        self.sizes=[len(s) for s,h,v,m in rows]
        # Uniformly distribute each orbit's averaging weight to its factors.
        for i,m in enumerate(self.sizes): Z[i]*=m**(1/3)
        mask=self.mask=np.array([m for s,h,v,m in rows],bool)
        self.U0=Z[mask]
        ids=np.full_like(Z,-1,dtype=np.int64);ids[mask]=np.arange(mask.sum())
        maps=np.array([ids[:,:,eq[f]][:,f] for f in range(3)]).transpose(1,2,0)
        valid=(maps>=0).all(axis=2)
        rowinds=np.broadcast_to(np.arange(eq.shape[1])[None,:],valid.shape)
        self.maps=maps[valid];self.rowinds=rowinds[valid]
        self.nb=eq.shape[1]
    def f(self,u,target=None):
        target=self.E if target is None else target
        return np.bincount(self.rowinds,weights=np.prod(u[self.maps],axis=1),minlength=self.nb)-target
    def contributions(self,u):
        # data are contiguous per orbit, the sparse expansion per seed is independent
        V=np.zeros_like(self.mask,dtype=float);V[self.mask]=u
        return np.prod(np.array([V[:,f,self.eq[f]] for f in range(3)]),axis=0)
    def jac(self,u):
        Y=np.zeros((self.nb,len(u)))
        X=u[self.maps]
        for f in range(3):
            vals=X[:,(f+1)%3]*X[:,(f+2)%3]
            np.add.at(Y,(self.rowinds,self.maps[:,f]),vals)
        return Y
    def refine(self,u,target,steps):
        return least_squares(lambda x:self.f(x,target),u,jac=self.jac,method='trf',max_nfev=steps,
                             ftol=2e-13,gtol=1e-11,xtol=2e-13)
    def normalized(self,u):
        v=np.zeros_like(self.mask,dtype=float);v[self.mask]=u
        N=np.maximum(np.linalg.norm(v,axis=2),1e-13)
        v*= (np.prod(N,axis=1)**(1/3))[:,None,None]/N[:,:,None]
        return v[self.mask]

def run(args):
    rows,eq,E=eig_seeds()
    base=Model(rows,eq,E)
    assert np.max(np.abs(base.f(base.U0)))<1e-10
    print('calibration',base.nb,len(base.U0),base.sizes,[list(x+1 for x in s) for s,h,v,m in rows],flush=True)
    mask=[j for j,(s,_,_,_) in enumerate(rows) if len(s)!=1]
    clean=Model([rows[j] for j in mask],eq,E)
    residual=clean.f(clean.U0)
    assert clean.rank==22
    print('drop',clean.nb,len(clean.U0),float(np.linalg.norm(residual)),flush=True)
    P=Path(args.out)
    rng=np.random.default_rng(args.seed)
    records=[]; best=1e20
    weights = np.linspace(0,1,args.steps+1)[1:]
    for rep in range(args.restarts):
        u=clean.U0.copy()
        if rep>0:u+=rng.standard_normal(len(u))*args.noise*(.3 if rep<4 else 1)
        for t in weights:
            target=E+residual*(1-t)
            rec=clean.refine(u,target,args.nfev)
            u=clean.normalized(rec.x)
            err=float(np.linalg.norm(clean.f(u,target)))
            row=dict(restart=rep,step=float(t),residual=err,nfev=rec.nfev,max=float(np.max(np.abs(u))))
            records.append(row)
            print(row,flush=True)
            if t==1 and err<best:
                best=err
                np.savez_compressed(P.with_suffix('.best.npz'),u=u,mask=clean.mask,eq=eq,E=E,error=err)
            P.write_text(json.dumps(dict(records=records,best=best,exact=False),indent=2))
    print("best",best,flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--restarts',type=int,default=5)
    p.add_argument('--steps',type=int,default=12)
    p.add_argument('--nfev',type=int,default=180)
    p.add_argument('--seed',type=int,default=491)
    p.add_argument('--noise',type=float,default=.25)
    p.add_argument('--out',required=True)
    run(p.parse_args())
