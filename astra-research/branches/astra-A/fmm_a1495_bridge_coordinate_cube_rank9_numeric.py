"""Finite numeric pilot on the exact shared-cube redistribution line."""
from pathlib import Path
import itertools as it,json,time
import numpy as np
from fmm_a1445_exact_finite_flip_breakpoints import read
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,marginal_pivots
def run(S,L,seed,t0):
 rng=np.random.default_rng(seed);X=tensor(S);I=marginal_pivots(X);V,d=compact(X);K=np.zeros(d)
 for t,z in V.items():K[t]=float(z)
 G=[np.array([[float(F[h].get(j,0))for F in S]for j in I[h]])for h in range(3)]
 W=[np.array([float(L[h].get(j,0))for j in I[h]])for h in range(3)]
 B=np.einsum('i,j,k->ijk',*W);BB=np.linalg.norm(B)**2
 best=(float('inf'),0);out=[]
 for it0,(drop,offset)in enumerate(it.product(range(len(S)),(0,0.12,0.4,0.8,1.3,1.8,2.4,3.0))):
    if time.monotonic()-t0>110:break
    C=[np.delete(F,drop,axis=1)for F in G]
    if offset:C=[F+offset*rng.normal(size=F.shape)for F in C]
    q=float(rng.choice([-2,-1,-0.5,0,0.5,1,2]))
    if not offset:q=float(rng.choice([-1,1]))
    checks=[]
    for i in range(8000):
        Z=K+q*B
        for h in range(3):
            a,b=(h+1)%3,(h+2)%3
            W0=np.einsum('ir,jr->ijr',C[a],C[b]).reshape(d[a]*d[b],9);J=Z.transpose(h,a,b).reshape(d[h],d[a]*d[b])
            C[h]=np.linalg.lstsq(W0,J.T,rcond=3e-13)[0].T
        E=np.einsum('ir,jr,kr->ijk',*C)-K;q=float(np.sum(B*E)/BB)
        if i%20==0 or i==7999:
            err=float(np.linalg.norm(E-q*B));checks.append(err)
            if err<1e-8:break
            if len(checks)>50 and abs(checks[-1]-checks[-14])<1e-10:break
        if i%100==0:
            s=[np.linalg.norm(F,axis=0).clip(1e-60)for F in C];g=(s[0]*s[1]*s[2])**(1.0/3)
            C=[F*(g/w)[None,:]for F,w in zip(C,s)]
    if err<best[0]:
        best=(err,q);obj=dict(seed=seed,drop=drop,noise=offset,step=i,error=err,lambda_pos=q,coordinates=I,factors=[F.tolist()for F in C])
        print('best',seed,err,q,'drop',drop,'noise',offset,flush=True)
        with Path(f'FMM-A1495-numeric-side-{seed}-inc-{it0}.json').open('x')as file:json.dump(obj,file)
    out.append(dict(drop=drop,noise=offset,steps=i,error=err,q=q))
    if err<1e-8:break
 return dict(best=best,checks=out)
def main():
 H,S=read('FMM-A1457-full-r153-core-variant-0.json');T=S[-21:]
 D=json.loads(Path('FMM-A1470-local-multiplus-closure-and-seed-contacts-result.json').read_text());M={k:[T[i]for i in J]for k,J in enumerate(D['packets'])}
 E=json.loads(Path('FMM-A1479-mixed-bridge-subspace-result.json').read_text());L=[ [{int(j):float(__import__('fractions').Fraction(v))for j,v in W.items()}for W in U['part']]for U in E];t0=time.monotonic();R=[run([F for j in I for F in M[j]],L[i],i,t0)for i,I in enumerate((range(7),range(7,14)))]
 with Path('FMM-A1495-bridge-coordinate-cube-rank9-numeric-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
