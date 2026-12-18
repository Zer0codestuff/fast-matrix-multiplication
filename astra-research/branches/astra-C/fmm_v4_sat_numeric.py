"""Numerical, non-certifying completion of SAT-supported Klein orbit signatures."""
from fmm_v4_laderman_search import Model,eig_seeds
from fmm_walsh_witness import D
from itertools import product
from pathlib import Path
import numpy as np
import argparse,json
V=((0,0,2),(0,0,1),(0,0,3))
G=np.array([[V[f][i]^V[(f+1)%3][j] for i,j in product(range(3),repeat=2)] for f in range(3)])
def make(spec,broad,rng):
    u,v,w=(spec[k] for k in ('u','v','w'))
    dims=[4]*u+[2]*v+[1]*w
    t2={}
    for s,k in enumerate(dims):
        if k==2:t2[s]=spec['modes'][str(s)]
    rows=[]
    for s,k in enumerate(dims):
        supp=spec['grade_supports'][s]
        if broad and k==4:
            mask=np.ones((3,9),bool)
        elif broad and k==2:
            tag=t2[s];ell=tag//4+1;a,b=divmod(tag%4,2)
            mask=np.array([[(int(ell & x).bit_count()%2==z) for x in G[f]] for f,z in enumerate((a,b,a^b))])
        else:
            mask=np.array([[x in supp[f] for x in G[f]] for f in range(3)],bool)
        F=rng.standard_normal((3,9))*.5
        F[~mask]=0
        rows.append((list(range(k)),[0],F,mask))
    return rows

def optimize_sweep(M,u,steps):
    ind=np.full_like(M.mask,-1,dtype=int);ind[M.mask]=np.arange(len(u))
    ls=[]
    for f in range(3):
      for l in range(9):
        ids=np.flatnonzero(M.mask[:,f,l])
        cols=ind[ids,f,l]
        rows=np.flatnonzero(M.eq[f]==l)
        idx1=ind[ids, (f+1)%3][:, M.eq[(f+1)%3,rows]]
        idx2=ind[ids, (f+2)%3][:, M.eq[(f+2)%3,rows]]
        ls.append((cols,rows,idx1,idx2))
    E=M.E
    for it in range(steps):
        for c,r,i,j in ls:
            if c.size==0:continue
            R=(u[i]*u[j])*((i>=0)&(j>=0))
            lam=np.sqrt(1e-4 if it<100 else 1e-7)
            H=np.concatenate((R.T,lam*np.eye(len(c))),axis=0)
            Y=np.concatenate((E[r],lam*u[c]),axis=0)
            u[c]=np.linalg.lstsq(H,Y,rcond=1e-11)[0]
        u=M.normalized(u)
    return u

def project0(M,u,rng,mode):
    if mode==0:return u
    vol=np.zeros_like(M.mask,dtype=float);vol[M.mask]=u
    active=[j for j in range(len(vol)) if all(any(M.mask[j,f]&(G[f]==0)) for f in range(3))]
    n=7 if mode==1 else 8
    if len(active)<n:return u
    rng.shuffle(active); J=active[:n]
    if n==7: scheme=D
    else:
        def e(a,b):return tuple(int(i==a and j==b) for i,j in product(range(2),repeat=2))
        scheme=[(e(i,k),e(k,j),e(j,i)) for i,j,k in product(range(2),repeat=3)]
    for j in active:
        for f in range(3):vol[j,f,G[f]==0]=0
    for j,s in zip(J,scheme):
        for f in range(3):vol[j,f,G[f]==0]=s[f]
    return vol[M.mask]

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--out',required=True);p.add_argument('--restarts',type=int,default=5)
    p.add_argument('--als',type=int,default=270);p.add_argument('--gn',type=int,default=300)
    p.add_argument('--u',type=int)
    args=p.parse_args()
    _,eq,E=eig_seeds()
    P=Path(args.out)
    specs=[]
    for a in (2,3) if args.u is None else [args.u]:
        j=json.loads(Path(f'C-FMM-51-v4-sat-u{a}.json').read_text())
        specs.extend(s for s in j if s['status']=='sat')
    records=[];best=1e20
    for s in specs:
      for i in range(args.restarts):
        rng=np.random.default_rng(s['u']*101+s['v']*1009+i)
        M=Model(make(s,i%2,rng),eq,E)
        u=project0(M,M.U0.copy(),rng,(i//2)%3)
        u=optimize_sweep(M,u,args.als)
        e0=float(np.linalg.norm(M.f(u)))
        rec=M.refine(u,E,args.gn)
        u=M.normalized(rec.x);val=float(np.linalg.norm(M.f(u)))
        row=dict(signature=(s['u'],s['v'],s['w']),restart=i,als=e0,error=val,max=float(np.max(np.abs(u))))
        print(row,flush=True)
        records.append(row)
        if val<best:
            best=val
            np.savez_compressed(P.with_suffix('.best.npz'),u=u,mask=M.mask,eq=eq,E=E,error=val,
                                signature=row['signature'])
        P.write_text(json.dumps(dict(records=records,best=best,exact=False),indent=2))
