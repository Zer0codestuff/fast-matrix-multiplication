"""Find new dirty-deforming directions beyond exact known curves, flips and ambient gauge."""
import json,struct
from fractions import Fraction as Q
from pathlib import Path
from collections import Counter
import numpy as np
from flint import nmod_mat
from verify_tensor import read
p=65521

def load_kernel(path):
    with open(path,'rb') as f:
        n,m=struct.unpack('<ii',f.read(8))
        layout=np.frombuffer(f.read(12*m),dtype='<i4').reshape(m,3)
    K=np.memmap(path,dtype='<u2',offset=8+12*m,mode='r',shape=(n,m))
    return layout,K
def ind(A):
    B=nmod_mat(A.shape[0],A.shape[1],A.ravel().tolist(),p)
    F,r=B.rref()
    return [next(j for j in range(F.ncols()) if int(F[i,j])) for i in range(r)]
def main():
    sh,T,_,_,sha=read(Path('FMM-D13-313-35-dirty-scheme.json'))
    dims=[sh[k]*sh[(k+1)%3] for k in range(3)]
    p0=[tuple(next(i for i,v in F if v%p) for F in row[1:3]) for row in T]
    def chart(i,k,j):
        return i*(sum(dims)-2)+sum(dims[:k])-min(k,2)+j-int(k<2 and p0[i][k]<j)
    dirty={int(t) for t in Path('packet_313_global_jacobian_dirty_slots.txt').read_text().split()}
    D=json.load(open('packet_313_global_tangent_generators_result.json'))['generators']
    layout,K=load_kernel('packet_313_full_tangent_65521.kernel')
    pos=[i for i,(j,_,_) in enumerate(layout) if j in dirty]
    ids=[chart(*map(int,layout[i])) for i in pos]
    I={j:i for i,j in enumerate(ids)}
    known=np.zeros((len(D),len(ids)),dtype=np.int64)
    for i,r in enumerate(D):
        for j,c in r['modular_generator']:
            if j in I:known[i,I[j]]=c
    A=np.array(K[:,pos],dtype=np.int64)
    J=[i for i,r in enumerate(A) if r.any()]
    layout2=[list(map(int,t.split())) for t in Path('packet_313_full_tangent_65521.supports').read_text().splitlines()]
    status={int(t.split()[0]):t.split()[1] for t in Path('packet_313_full_tangent_exact_replay_result.txt').read_text().splitlines()[1:]}
    def loop(order,name):
        U=sorted(J,key=order)
        Z=np.concatenate([known,A[U,:]],axis=0).T.copy()
        pivot=ind(Z)
        p0=sum(i<len(D) for i in pivot);V=[]
        for i in pivot:
            if i<len(D):continue
            j=U[i-len(D)];u,ns,ds,nnz,dnz=layout2[j]
            M=K[j,:]
            v=[(a,b) for a,b in sorted(Counter((int(slot),int(ax)) for slot,ax,z in layout[np.flatnonzero(M)]).items())]
            V.append(dict(vector=j,status_two_prime=status[j],free=u,slots=ns,dirty_slots=ds,nnz=nnz,dirty_nnz=dnz,
                          changed_modes=v))
        print(name,'projected rank',len(pivot),'known projected',p0,'new',len(V),flush=True)
        for v in V[:15]:print({k:t for k,t in v.items() if k!='changed_modes'},flush=True)
        return dict(projected_tangent_rank=len(pivot),known_projected_dimension=p0,new=V)
    D0=dict(sha=sha,prime=p,global_basis=K.shape[0],structured_full=len(D),
        total_slot_order=loop(lambda i:(layout2[i][1],layout2[i][2],layout2[i][3]),'slots'),
        dirty_slot_order=loop(lambda i:(layout2[i][2],layout2[i][1],layout2[i][3]),'dirty'))
    Path('packet_313_full_tangent_analyze_result.json').write_text(json.dumps(D0,indent=2)+'\n')
if __name__=='__main__':main()
