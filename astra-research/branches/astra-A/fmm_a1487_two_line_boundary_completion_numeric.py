"""Finite two-line masked completion pilot (rank9), leaving all eight interface coefficients free."""
from pathlib import Path
import itertools as it,json,time
import numpy as np
import sympy as sp
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1454_cyclic_seven_surgery import lift_basis
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project

def sample(U,side,L,t0):
 rng=np.random.default_rng(1487+side);X=tensor(U);A=[];R=[]
 for h in range(3):
    V=lift_basis(X,h);J=[]
    from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
    B=pivots(L[h])
    for F in V:
        if residue(F,B):J.append(F);B=pivots([*B.values(),F])
    assert len(J)==5
    D=sp.Matrix([[sp.Rational(v.get(i,0))for v in [*J,*L[h]]]for i in range(36)])
    P=list(D.T.rref()[1]);B=D[P,:].inv()
    N=sp.zeros(7,36)
    for i,k in enumerate(P):N[:,k]=B[:,i]
    R.append(N)
    A.append(np.array([[float(sum(sp.Rational(z)*N[j,i]for i,z in F[h].items()))for F in U]for j in range(7)]))
 Z={t:sp.Rational(v)for t,v in X.items()}
 for h,N in enumerate(R):Z=project(Z,h,[N[j,:].T for j in range(7)])
 K=np.zeros((7,7,7))
 for t,v in Z.items():K[t]=float(v)
 assert np.linalg.norm(np.einsum('ir,jr,kr->ijk',*A)-K)<1e-8
 mask=np.ones((7,7,7),dtype=bool);mask[5:,5:,5:]=False
 bx=np.array([i for i in range(49)if i//7<5 or i%7<5])
 d=[];best=float('inf')
 for it0,(drop,noise)in enumerate(it.product(range(10),(0.,0.07,0.2,0.5,1.0,1.5,2.0))):
    if time.monotonic()-t0>110:break
    C=[np.delete(F,drop,axis=1)for F in A]
    if noise:C=[F+noise*rng.normal(size=F.shape)for F in C]
    r=[]
    for step in range(2600):
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            W0=np.einsum('ir,jr->ijr',C[a],C[b]).reshape(49,9);J=K.transpose(h,a,b).reshape(7,49)
            C[h][:5]=np.linalg.lstsq(W0,J[:5].T,rcond=3e-13)[0].T
            C[h][5:]=np.linalg.lstsq(W0[bx],J[5:,bx].T,rcond=3e-13)[0].T
        if step%20==0 or step==2599:
            n=float(np.linalg.norm((np.einsum('ir,jr,kr->ijk',*C)-K)[mask]));r.append(n)
            if n<1e-9:break
            if len(r)>30 and abs(r[-1]-r[-10])<1e-10:break
        if step%100==0:
            s=[np.linalg.norm(F,axis=0).clip(1e-60)for F in C];g=(s[0]*s[1]*s[2])**(1.0/3)
            C=[F*(g/w)[None,:]for F,w in zip(C,s)]
    d.append(dict(drop=drop,noise=noise,step=step,error=n))
    if n<best:
        best=n;J=np.einsum('ir,jr,kr->ijk',*C)-K
        print('side',side,'best',n,'drop',drop,'noise',noise,'shift',J[5:,5:,5:],flush=True)
        with Path(f'FMM-A1487-two-line-boundary-side-{side}-inc-{it0}.json').open('x')as file:json.dump(dict(side=side,drop=drop,noise=noise,err=n,patch=J[5:,5:,5:].tolist(),factors=[F.tolist()for F in C]),file)
    if n<1e-9:break
 return dict(side=side,best=best,checks=d)
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());W={15:Q(1),20:Q(1)};Z=[];tt=time.monotonic()
 for i,I in enumerate((range(7),range(7,14))):
    A=[F for j in I for F in M[j]];L=[[W,{int(k):Q(q)for k,q in E[i]['part'][h].items()}]for h in range(3)]
    Z.append(sample(A,i,L,tt))
 with Path('FMM-A1487-two-line-boundary-completion-numeric-result.json').open('x')as file:json.dump(Z,file,indent=2)
if __name__=='__main__':main()
