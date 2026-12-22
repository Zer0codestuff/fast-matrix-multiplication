"""Bounded constructive continuation with the exterior cube kept as a hard equality."""
import itertools as it,json,time,random
from pathlib import Path
import numpy as np
from fmm_a1521_masked_rank14_completion_search import setup
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import marginal_pivots
import sympy as sp

def other_refs():
 _,S=read('FMM-A1457-full-r153-core-variant-0.json');R=S[-14:]
 A=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text());L=dict(A['formula'][0][2]);P=marginal_pivots(tensor(R))
 _,S2=read('FMM-A1538-inner-sequential-v2-3-r153.json');R2=S2[-14:]
 V=[]
 for h in range(3):
    v=sp.Matrix([sp.Rational(L.get(i,0))for i in P[h]])
    if h==2:v=-v
    k=next(k for k,u in enumerate(v)if u)
    G=sp.Matrix.hstack(*(sp.eye(9)[:,j]for j in range(9)if j!=k),v).inv()
    X=G*sp.Matrix(9,14,lambda i,j:sp.Rational(R2[j][h].get(P[h][i],0)))
    V.append(np.array(X,dtype=float))
 return V
def main():
 around,T,mask=setup()
 bases=[around,other_refs()]
 assert all(np.max(abs(np.einsum('ir,jr,kr->ijk',*V)-T[:9,:9,:9])) < 1e-10 for V in bases)
 B=[np.moveaxis(T,h,0).copy().reshape(10,100)for h in range(3)]
 H=[np.moveaxis(mask,h,0).copy().reshape(10,100) for h in range(3)]
 for q in H:q[9,99]=False
 seed=np.random.default_rng(349334);best=(float('inf'),None,None);best_final=(float('inf'),None,None);trace=[];lim=time.monotonic()+82
 for j in range(72):
    if time.monotonic()>lim:break
    typ=j%6;v0=bases[j%2]
    A=[np.vstack([u,np.zeros((1,14))])+seed.normal(size=(10,14))*(.02 if typ<4 else .18)for u in v0]
    A=[a[:,seed.permutation(14)]for a in A] if typ==5 else A
    L=.03 if typ in (0,1,2)else 1.0
    if typ in (0,2,4):k=seed.integers(14);[a.__setitem__((9,k),L**(1/3))for a in A]
    else:
        z=seed.choice(14,3,replace=False)
        for a in A:a[9,z]=L**(1/3)*np.array([.55,.65,.85])
    maxerr=0;bad=False
    for target in ([.03,.12,.32,.6,1.] if L<1 else [1.]):
      for k in range(180 if target==1 else 95):
        if time.monotonic()>lim:break
        for h in range(3):
            a,b=[i for i in range(3)if i!=h]
            Gamma=(A[a][:,None,:]*A[b][None,:,:]).reshape(100,14)
            for i,U in enumerate(H[h]):
                if i<9:
                    A[h][i,:]=np.linalg.lstsq(Gamma[U,:],B[h][i,U],rcond=1e-11)[0]
                    continue
                g=Gamma[99,:];ng=g@g
                if ng<1e-22:bad=True;break
                p=g*(target/ng);J=np.eye(14)-np.outer(g,g)/ng
                M=Gamma[U,:];q=B[h][i,U]-M@p
                z=np.linalg.lstsq(M@J,q,rcond=1e-11)[0]
                A[h][i,:]=p+J@z
            if bad:break
        if bad:break
        N=np.stack([np.linalg.norm(a,axis=0).clip(1e-16)for a in A]);gz=np.prod(N,axis=0)**(1/3)
        A=[a*g/n for a,g,n in zip(A,[gz]*3,N)]
        if k%10==0 or k==179 or k==94:
            U0=np.einsum('ir,jr,kr->ijk',*A)
            T[9,9,9]=target
            err=np.linalg.norm((U0-T)[mask])
            maxerr=max(maxerr,abs(U0[9,9,9]-target))
            if err<best[0]:best=(err,[a.tolist()for a in A],(j,k,target))
            if target==1 and err<best_final[0]:
                best_final=(err,[a.tolist()for a in A],(j,k,target))
                print('best hard-cube',j,k,err,'cube',U0[9,9,9],'max',max(np.max(abs(a)) for a in A),flush=True)
            if err<1e-8:break
      if bad or time.monotonic()>lim:break
    if not bad:trace.append(dict(seed=j,iterations=k+1,residual=err,target=target,hard_cube_error=maxerr,max_factor=max(np.max(abs(a))for a in A)))
    if best_final[0]<1e-8:break
 R=dict(best_any=best,best_at_one=best_final,traces=trace)
 with Path('FMM-A1611-completion-hard-cube-continuation-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
