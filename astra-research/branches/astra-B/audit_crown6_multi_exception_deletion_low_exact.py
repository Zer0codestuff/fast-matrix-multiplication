"""Verify Schur minors are zero in Q[a,b,c,d]/((a,b)^2,(c,d)^2)."""
from itertools import product,combinations
from pathlib import Path
from flint import fmpq_mat,fmpq
import numpy as np
import sys,json,time
from certify_crown6_two_exception_deletion_macaulay import build,C,N,L,V,P,rcols
E=sorted(e for e in product(range(2),repeat=4)if sum(e[:2])<=1 and sum(e[2:])<=1)
D={e:i for i,e in enumerate(E)}
K=[(i,j,D[tuple(x+y for x,y in zip(a,b))])for i,a in enumerate(E)for j,b in enumerate(E)if tuple(x+y for x,y in zip(a,b))in D]
one=np.array([6*int(e==(0,0,0,0))for e in E],dtype=np.int64)
a,b,c,d=[np.array([6*int(e==tuple(int(k==j)for k in range(4)))for e in E],dtype=np.int64)for j in range(4)]
ctr=one+(a+c-b-d)//6
def mul(A,B):
    C=[0]*len(E)
    for i,j,k in K:C[k]+=A[i]*B[j]
    return C
def run():
    fn=Path(sys.argv[1]);H=json.loads(fn.read_bytes());T=[];tt=time.monotonic()
    seeds=H['seeds']
    for seed in seeds:
        G,_,X0=build(6,seed); F=np.array([[a*x for x in G[j]]for j,a in C],dtype=np.int64)
        I=rcols(F%P,P);assert len(I)==101
        XP=np.asarray(X0,dtype=np.int64)
        # Basis of the concise equal-sum hyperplane: one free coordinate
        # on each of the other eleven slots, offset in the last B slot.
        Y=XP[:,:11].copy()
        Y[:,:6]+=XP[:,11,None];Y[:,6:]-=XP[:,11,None]
        assert len(rcols(Y%P,P))==5
        U=fmpq_mat(F[np.ix_(I,I)].tolist());X=np.array(X0,dtype=np.int64)
        A=X[:,:L].sum(axis=1);B=X[:,L:].sum(axis=1)
        H0=(L*X[:,0]-A,L*X[:,L]+A,A+B)
        M=[]
        for i0 in range(2,6):
            Z=np.stack([one+(a if i==0 else c if i==i0 else 0)for i in range(6)]+[ctr+(b if i==0 else d if i==i0 else 0)for i in range(6)])
            W=X@Z
            for e,f in combinations(H0,2):
                V0=[(e[j]*f[k]-e[k]*f[j])*W[i]+(e[k]*f[i]-e[i]*f[k])*W[j]+(e[i]*f[j]-e[j]*f[i])*W[k]for i,j,k in V]
                M.append([[int(z)*s for z in mul(V0[j//N],Z[j%N])]for i in I for j,s in [C[i]]])
        W1=fmpq_mat(np.concatenate(M,axis=1).tolist());sol=U.solve(W1)
        for i0 in range(4):
            q0=i0*27
            W2=fmpq_mat([[W1[i,q0+j]for j in range(27)]for i in range(101)])
            S=W2.transpose()*fmpq_mat([[sol[i,q0+j]for j in range(27)]for i in range(101)])
            Q={}
            for i,j in product(range(3),repeat=2):
                A0=[fmpq(0) for z in E]
                for u,v,w in K:A0[w]+=S[len(E)*i+u,len(E)*j+v]
                Q[i,j]=A0
            for i,j in combinations(range(3),2):
                for k,l in combinations(range(3),2):
                    u=mul(Q[i,k],Q[j,l]);v=mul(Q[i,l],Q[j,k]);assert u==v,(seed,i0,i,j,k,l)
        T.append([seed,324])
        if len(T)%20==0:print(len(T),time.monotonic()-tt,flush=True)
    Path('B-E35-CROWN6-MULTI-EXCEPTION-DELETION-LOW-EXACT.json').write_text(json.dumps(dict(modular_file=fn.name,low_vanishing=True,number_exact_checks=sum(q[1]for q in T),rows=T),indent=2)+'\n')
    print('low exact',len(T),sum(q[1]for q in T),time.monotonic()-tt,flush=True)
if __name__=='__main__':run()
