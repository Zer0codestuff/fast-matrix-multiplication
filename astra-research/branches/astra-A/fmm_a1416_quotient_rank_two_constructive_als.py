"""Numerical search in known clean-pin affine completion; verify every rational candidate exactly."""
from pathlib import Path
import itertools as it,json,time
from fractions import Fraction as Q
import numpy as np
from scipy import sparse
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor as expand
from fmm_a1406_physical_core_rank11_numerical_constructive_pilot import balance,gauge
def make(R):
    d=R['shape'];flat=lambda t:(t[0]*d[1]+t[1])*d[2]+t[2]
    X={flat(t):Q(z)for t,z in R['tensor']};L=[]
    for A in R['pin_vectors']:
        h=next(h for h in range(3)if str(h)not in A)
        Z=[{i:Q(v)for i,v in enumerate(A[str(a)])if Q(v)} if a!=h else None for a in range(3)]
        for i in range(d[h]):
            Z[h]={i:Q(1)}
            L.append({flat(t):Z[0][t[0]]*Z[1][t[1]]*Z[2][t[2]]for t in it.product(*(B.keys()for B in Z))})
    n=np.prod(d);P=pivots(L);T=residue(X,P)
    J=[i for i in range(n)if i not in P];D={i:j for j,i in enumerate(J)}
    row=[];col=[];v=[]
    for i in range(n):
        U=residue({i:Q(1)},P)
        for k,z in U.items():row.append(D[k]);col.append(i);v.append(float(z))
    W=sparse.csr_matrix((v,(row,col)),shape=(len(J),n))
    return W,np.array([float(T.get(i,0))for i in J]),T,P,flat,d

def jac_seed(A,h):
    r=A[0].shape[1];m=A[h].shape[0];S=list(A);C=[]
    for i in range(m):
        k=np.zeros(m);k[i]=1;S[h]=np.repeat(k[:,None],r,axis=1)
        C.append(np.einsum('ir,jr,kr->ijkr',*S,optimize=True).reshape(-1,r))
    return np.column_stack(C)

def als(A,W,T,steps):
    for k in range(steps):
        for h in range(3):
            M=W@jac_seed(A,h)
            A[h]=np.linalg.lstsq(M,T,rcond=1e-12)[0].reshape(A[h].shape)
        if k%10==0:
            A=balance(A)
            if np.linalg.norm(W@np.einsum('ir,jr,kr->ijk',*A).reshape(-1)-T)<1e-9:break
    return A,float(np.linalg.norm(W@np.einsum('ir,jr,kr->ijk',*A).reshape(-1)-T))
def exact(A,T,P,flat):
    A=gauge(A)
    for D in (2,4,8,12,24,64,256,1024,4096):
        E=[[{j:Q(float(v)).limit_denominator(D)for j,v in enumerate(W[:,k])if Q(float(v)).limit_denominator(D)}for W in A]for k in range(A[0].shape[1])]
        U={flat(t):z for t,z in expand(E).items()if z}
        if residue(U,P)==T:return E
def main():
 H=json.loads(Path('FMM-A1415-clean-slices-reduce-two-plus-cores-result.json').read_text())
 D=json.loads(Path('FMM-A1416-exact-clean-residual-seeds-result.json').read_text());rr=np.random.default_rng(1416)
 t0=time.monotonic();R=[]
 for idx in (3,2,1):
    if time.monotonic()-t0>140:break
    A=next(a for a in H if a['idx']==idx);B=next(a for a in D if a['idx']==idx)
    W,T,E,P,fl,d=make(A);n=A['allowance']
    S=[np.zeros((k,len(B['terms'])))for k in d]
    for j,U in enumerate(B['terms']):
        for h,V in enumerate(U):
            for i,z in V:S[h][i,j]=float(Q(z))
    best=10**9;L=[];Z=[]
    for j in range(75):
        if time.monotonic()-t0>140:break
        loss=j%S[0].shape[1];I=[i for i in range(S[0].shape[1])if i!=loss]
        q=[0.0,0.01,0.05,0.12,0.25][(j//5)%5]
        if j>16 and j%4==0:A0=[rr.normal(size=(k,n))for k in d]
        else:A0=[U[:,I]+rr.normal(scale=q,size=(U.shape[0],n))for U in S]
        X,r=als(A0,W,T,160 if n<=5 else 240)
        L.append(float(r))
        if r<best:
            best=r;print(idx,j,'best',best,flush=True)
        if r<1e-6 and (F:=exact(X,E,P,fl)) is not None:
            Z=[[[[i,str(z)]for i,z in X.items()]for X in W]for W in F]
            print('EXACT QUOTIENT',idx,flush=True);break
    R.append(dict(idx=idx,best=best,errors=L,exact=Z))
    if Z:break
 with Path('FMM-A1416-quotient-rank-two-constructive-als-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
