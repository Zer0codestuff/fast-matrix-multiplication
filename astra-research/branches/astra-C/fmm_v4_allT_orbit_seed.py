"""Moore–Russell tetrahedral 25 verified exactly; try a V4-equivariant 22 truncation."""
from itertools import product,permutations
from pathlib import Path
import numpy as np
import argparse,json
from fmm_v4_laderman_search import Model

V=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],dtype=np.int64)
G=np.array([i^j for i,j in product((1,2,3),repeat=2)],dtype=np.int64)
T=np.empty((9,9,9),dtype=np.int64)
E0=np.zeros_like(T)
for i,j,k in product(range(3),repeat=3):
    E0[3*i+k,3*k+j,3*j+i]=1
m=lambda i,j:np.outer(V[i],V[j]-V[i]).ravel()
I=np.eye(3,dtype=np.int64).ravel()
def products():
    T=64*np.einsum('a,b,c->abc',I,I,I)
    for i,j,k in permutations(range(4),3):
        T+=np.einsum('a,b,c->abc',m(i,j),m(j,k),m(k,i))
    assert np.array_equal(T,64*E0),int(np.max(np.abs(T-64*E0)))
    eq=np.array([p for p in product(range(9),repeat=3) if G[p[0]]^G[p[1]]^G[p[2]]==0],int).T
    E=E0[tuple(eq)].astype(float)
    rows=[]
    for j,k in permutations(range(1,4),2):
        V0=np.array([m(0,j),m(j,k),m(k,0)])/4
        rows.append((list(range(4)),[0],V0,np.ones((3,9),bool)))
    rows.append(([0],list(range(4)),np.array([I,I,I],float),np.tile(G==0,(3,1))))
    M=Model(rows,eq,E)
    assert np.max(np.abs(M.f(M.U0)))<1e-12
    return rows,eq,E

def run(args):
    O,eq,E=products()
    print('Moore–Russell exact 729; V4 patterns',len(E),flush=True)
    records=[];best=1e20
    Q=Path(args.out)
    rng=np.random.default_rng(args.seed)
    for p0 in ((0,0,0),(0,1,1),(1,2,3)):
     for d in range(1):
      rows=[z for i,z in enumerate(O) if i!=d]
      masks=np.array([G==p for p in p0])
      old=O[d][2]*masks
      old=old*4**(1/3)
      rows.append(([0],list(range(4)),old,masks))
      M=Model(rows,eq,E)
      for rep in range(args.restarts):
        seeds=M.U0.copy()
        if rep!=0:seeds+=rng.standard_normal(len(seeds))*[.05,.2,.6,1.2][(rep-1)%4]
        B=M.refine(seeds,E,args.gn);X=M.normalized(B.x)
        val=np.linalg.norm(M.f(X))
        row=dict(dropped=d,fixed_grade=p0,restart=rep,error=float(val),max=float(np.max(np.abs(X))))
        print(row,flush=True)
        records.append(row)
        if val<best:
            best=val
            np.savez_compressed(Q.with_suffix('.best.npz'),u=X,eq=eq,E=E,mask=M.mask,error=val)
        Q.write_text(json.dumps(dict(records=records,best=float(best),exact=False),indent=2))
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument('--seed',type=int,default=631)
    p.add_argument('--gn',type=int,default=500)
    p.add_argument('--restarts',type=int,default=8)
    p.add_argument('--out',required=True)
    run(p.parse_args())
