"""Public Huang--Landsberg Thm 3.1 example shapes and candidate embeddings."""
import itertools, json, numpy as np
from F730_triangular_linear_rank_scout import rank, P
III=[[1,0,0,0,-3,-5],[0,1,0,0,-4,-6],[0,0,1,0,2,0],[0,0,0,1,0,2],[2,0,3,5,0,0],[0,2,4,6,0,0]]
IV=[[1,2,0,0,-5,-6],[0,1,0,0,0,-5],[0,0,1,2,3,4],[0,0,0,1,0,3],[3,4,5,6,0,0],[0,3,0,5,0,0]]
def coeff(X):
    a=np.asarray(X,dtype=np.int64)
    return np.array([np.sign(a)*(abs(a)==i) for i in range(1,1+np.max(abs(a)))])
def skew(n):
    ns=[]
    for j,k in itertools.combinations(range(n),2):
        a=np.zeros((n,n),dtype=np.int64);a[j,k]=1;a[k,j]=-1;ns.append(a)
    return np.array(ns)
def wedge(n):
    idx={k:i for i,k in enumerate(itertools.combinations(range(n),2))}
    ns=[]
    for j in range(n):
        a=np.zeros((len(idx),n),dtype=np.int64)
        for k in range(n):
            if k!=j:a[idx[min(j,k),max(j,k)],k]=1 if j<k else -1
        ns.append(a)
    return np.array(ns)
def get(A):
    a,b,c,d=A; z=np.zeros(a.shape,dtype=np.int64)
    return [int(rank(K)) for K in (np.block([[a,b,c*0+d],[c,d,z],[z,z,c]]),np.block([[a,b],[c,d]]))]
def main():
    H={'I':skew(5),'II':wedge(5),'IIdual':wedge(5).transpose(0,2,1),'III':coeff(III),'IIId':coeff(III).transpose(0,2,1),'IV':coeff(IV),'IVd':coeff(IV).transpose(0,2,1)}
    rng=np.random.default_rng(732)
    out={}
    for name,Q in H.items():
        m=len(Q);best=[0,0]; witnesses=[None,None]
        modes=([np.eye(m,dtype=np.int64)[list(s)] for s in itertools.permutations(range(m),4)] if m<9 else [])
        modes+= [rng.integers(-2,3,size=(4,m),dtype=np.int64) for k in range(1000)]
        for x in modes:
            v=get(np.einsum('ij,jkl->ikl',x,Q))
            for j in range(2):
                if v[j]>best[j]: best[j]=v[j];witnesses[j]=x.tolist()
        out[name]=(best,witnesses)
        print(name,best,flush=True)
    with open('F732-public-rank-four-atlas-scout.json','w')as f:json.dump(out,f,indent=2,sort_keys=True)
if __name__=='__main__':main()
