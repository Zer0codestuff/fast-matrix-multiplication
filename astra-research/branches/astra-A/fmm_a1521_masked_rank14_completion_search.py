"""Small bounded numerical falsification pilot for A1463's equality completion."""
from pathlib import Path
import itertools as it,json,time
import numpy as np
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
import sympy as sp

def setup():
    _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
    H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(H['formula'][0][2]);P=marginal_pivots(tensor(R))
    U=[]
    for h in range(3):
        v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
        if h==2:v=-v
        k=next(k for k,u in enumerate(v)if u)
        F=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v).inv()
        X=F*sp.Matrix(9,14,lambda i,j:sp.Rational(R[j][h].get(P[h][i],0)))
        U.append(np.array(X,dtype=float))
    T=np.zeros((10,10,10));T[:9,:9,:9]=np.einsum('ir,jr,kr->ijk',*U);T[9,9,9]=1
    mask=np.ones(T.shape,dtype=bool);mask[:,9,8]=False;mask[8,:,9]=False;mask[9,8,:]=False
    assert mask.sum()==970
    return U,T,mask

def main():
    around,T,mask=setup()
    B=[np.moveaxis(T,h,0).copy().reshape(10,100)for h in range(3)]
    H=[np.moveaxis(mask,h,0).reshape(10,100) for h in range(3)]
    seed=np.random.default_rng(349328);best=(float('inf'),None,None);trace=[];lim=time.monotonic()+70
    for j in range(42):
        if time.monotonic()>lim:break
        typ=j%3
        if typ==0:A=[np.vstack([u,seed.normal(size=(1,14))*.6])+seed.normal(size=(10,14))*.02 for u in around]
        elif typ==1:
            k=seed.integers(14);A=[np.vstack([u,np.zeros((1,14))])+seed.normal(size=(10,14))*.1 for u in around]
            for f in A:f[:,k]=np.eye(10)[:,9]+seed.normal(size=10)*.02
        else:A=[seed.normal(size=(10,14))*.7 for _ in range(3)]
        for k in range(285):
            for h in range(3):
                a,b=[i for i in range(3)if i!=h]
                Gamma=(A[a][:,None,:]*A[b][None,:,:]).reshape(100,14)
                for i,U in enumerate(H[h]):
                    A[h][i,:]=np.linalg.lstsq(Gamma[U,:],B[h][i,U],rcond=1e-11)[0]
            N=np.stack([np.linalg.norm(a,axis=0).clip(1e-20)for a in A]);gz=np.prod(N,axis=0)**(1/3)
            A=[a*g/n for a,g,n in zip(A,[gz]*3,N)]
            if k%10==0 or k==284:
                rr=np.linalg.norm((np.einsum('ir,jr,kr->ijk',*A)-T)[mask])
                if rr<best[0]:best=(rr,[a.tolist()for a in A],(j,k));print('best',j,k,rr,flush=True)
                if rr<1e-8:break
        trace.append(dict(seed=j,iterations=k+1,error=rr,max_factor=max(np.max(abs(a))for a in A)))
        if best[0]<1e-8:break
    R=dict(best=best[0],point=best[2],factors=best[1],traces=trace)
    with Path('FMM-A1521-completion-rank14-masked-als-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
