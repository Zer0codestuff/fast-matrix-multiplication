"""Numerical CP proposals (never proof) for the full edge pair."""
from pathlib import Path
from fractions import Fraction as F
import gzip,json,sys
from time import perf_counter
import numpy as np
from merge_weighted_pairs_exact import load,read
from scout_one_vertex_pair_kernels import trace_post_e20
from rankone_slice_locus_packets import exact_rows
from scout_fixed_packet24_als import cp_tensor,proposal
HERE=Path(__file__).resolve().parent

def make():
    d=27;T=trace_post_e20(d);C={5,6};g={i:t for i,(t,s) in enumerate(T) if t[0]=='edge' and set(t[1])==C}
    p=HERE/'49x54x53_m60246_Q_global_marked_drop.txt.gz';J=sorted(g,key=lambda j:(g[j][1],g[j][2][0]))
    with gzip.open(p,'rt') as s:load(s);W={j:read(L) for j,L in enumerate(s) if j in g}
    Q=[W[i] for i in J];D=[];X=[];raw=[];weights=np.cbrt(np.array([float(w) for w,V in Q]))
    for j in range(3):
        F0=[dict(V[j]) for w,V in Q];Y=sorted({i for g in F0 for i in g})
        U=[[g.get(i,0) for g in F0] for i in Y];B,_=exact_rows(U)
        A=np.array(B,dtype=np.float64);S=np.linalg.svd(A*weights[None,:],full_matrices=False)
        D.append(S[2]);X.append(S[0]*S[1][None,:]);raw.append(A)
    return D,X,raw

def jac(A,active):
    u,v,w=A;n,m,l=map(len,A);r=u.shape[1];t=[]
    for k,i,j in active:
        if k==0:
            z=np.zeros((n,m,l));z[i]=v[:,j,None]*w[None,:,j]
        elif k==1:
            z=np.zeros((n,m,l));z[:,i,:]=u[:,j,None]*w[None,:,j]
        else:
            z=np.zeros((n,m,l));z[:,:,i]=u[:,j,None]*v[None,:,j]
        t.append(z.ravel())
    return np.column_stack(t)

def lm(T,A,limit=120):
    A=[a.copy() for a in A];n=tuple(map(len,A));h=A[0].shape[1]
    fixed=[None,np.argmax(np.abs(A[1]),axis=0),np.argmax(np.abs(A[2]),axis=0)]
    for j in [1,2]:
        s0=A[j][fixed[j],np.arange(h)].copy();A[j]/=s0;A[0]*=s0
    active=[(k,i,j) for k in range(3) for i in range(n[k]) for j in range(h) if not k or i!=fixed[k][j]]
    N=np.linalg.norm(T);b=(cp_tensor(A)-T).ravel();best=np.linalg.norm(b);go=1e-5;start=perf_counter()
    for l in range(limit):
        J=jac(A,active);H=J.T@J;rhs=-J.T@b;z=np.diag(H).copy();good=False
        for e in range(12):
            try:D=np.linalg.solve(H+np.diag(go*np.maximum(z,1e-12)),rhs)
            except np.linalg.LinAlgError:go*=10;continue
            R=[Y.copy() for Y in A]
            for (k,i,j),a in zip(active,D):R[k][i,j]+=a
            a=(cp_tensor(R)-T).ravel();s=np.linalg.norm(a)
            if s<best:
                A,b,best=R,a,s;good=True;go=max(go/3,1e-14);break
            go*=6
        if l%10==0 or not good or best/N<1e-12:print(' lm',l,'error',best/N,'damp',go,'norm',max(np.linalg.norm(Y,axis=0).max() for Y in A),'time',round(perf_counter()-start,1),flush=True)
        if not good or best/N<1e-12:break
    return best/N,A

def save(path,A,T,X,raw,b):
    V=[R@U for R,U in zip(X,A)]
    np.savez(path,tensor=T,a=A[0],b=A[1],c=A[2],raw_a=V[0],raw_b=V[1],raw_c=V[2],old_a=raw[0],old_b=raw[1],old_c=raw[2],relative_residual=b)

def run(rep,steps):
    E,X,raw=make();T=cp_tensor(E);rng=np.random.default_rng(74446);before=perf_counter();path=HERE/'d27-bulk-edges-rank23-weighted-best.npz'
    if len(sys.argv)>3 and sys.argv[3]=='refine':
        Z=np.load(path);V=[Z[x] for x in ('a','b','c')];z,C=lm(T,V,300);save(HERE/'d27-bulk-edges-rank23-weighted-refined.npz',C,T,X,raw,z);return
    best=1.
    for i in range(rep):
        drop=i%24;eps=[0,0.02,0.08,0.2,0.45][(i//24)%5]
        A=[np.delete(Y,drop,axis=1) for Y in E]
        for Y in A:Y+=eps*np.linalg.norm(Y,axis=0)*rng.normal(size=Y.shape)/np.sqrt(Y.shape[0])
        b,D,z=proposal(T,A,steps)
        if b<best:
            best=b;save(path,D,T,X,raw,b)
            print('best',i,'drop',drop,'noise',eps,'resid',b,'iterations',z,'norm',max(np.linalg.norm(Y,axis=0).max() for Y in D),'time',round(perf_counter()-before,1),flush=True)
            if b<2e-6:
                q,C=lm(T,D,100);save(HERE/'d27-bulk-edges-rank23-weighted-refined.npz',C,T,X,raw,q)
                if q<1e-12:return
        if i%10==0:print('run',i,'error',b,flush=True)
    Z=np.load(path);V=[Z[x] for x in ('a','b','c')];z,C=lm(T,V,220);save(HERE/'d27-bulk-edges-rank23-weighted-refined.npz',C,T,X,raw,z)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
