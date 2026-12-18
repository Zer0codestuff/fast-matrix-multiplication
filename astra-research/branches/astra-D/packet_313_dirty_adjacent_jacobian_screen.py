"""Find fixed clean slots that can couple to the full 35-slot exact dirty tangent system."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
import numpy as np
from flint import nmod_mat

def main():
    H=Path('packet_313_global_sparse_jacobian.in')
    L=H.read_text().splitlines();p,n,*d=map(int,L[0].split())
    V=[]
    for s in L[1:]:
        rr=list(map(int,s.split()));W=[]
        for k in range(3):
            m,*rr=rr;W.append(rr[:2*m]);rr=rr[2*m:]
        assert not rr
        V.append(W)
    I={int(t) for t in Path('packet_313_global_jacobian_dirty_slots.txt').read_text().split()}
    S=np.asarray((d[1]*d[2],d[2],1),dtype=np.int64)
    def cols(T):
        for k in range(3):
            q=(k+1)%3;r=(k+2)%3
            U=np.array(T[q],dtype=np.int64).reshape(-1,2);W=np.array(T[r],dtype=np.int64).reshape(-1,2)
            X=(U[:,0,None]*S[q]+W[None,:,0]*S[r]).ravel()
            Y=(U[:,1,None]*W[None,:,1]%p).ravel()
            for a in range(d[k]):
                if k<2 and a==T[k][0]:continue
                yield (k,a),X+a*S[k],Y
    cover=np.zeros(np.prod(d),dtype=np.bool_)
    for j in I:
        for c,x,y in cols(V[j]):cover[x]=True
    stats=Counter();found=[]
    for j in range(len(V)):
        if j in I:continue
        row={}
        F=[]
        for c,x,y in cols(V[j]):
            i=len(F);F.append(c)
            mask=~cover[x]
            for a,b in zip(x[mask],y[mask]):
                row.setdefault(int(a),[]).append((i,int(b)))
        ok=np.ones(len(F),dtype=np.bool_)
        rank=0
        while True:
            new=[]
            for a,r in row.items():
                O=[t for t,w in r if ok[t]]
                if len(O)==1:new.append(O[0])
            if not new:break
            ok[new]=False
        idx=np.flatnonzero(ok)
        n=len(idx)
        rank=len(F)-n
        new={int(j):i for i,j in enumerate(idx)}
        if n:
            A=[]
            for r in row.values():
                z=np.zeros(n,dtype=np.int64)
                has=False
                for l,v in r:
                    m=new.get(l)
                    if m is None:continue
                    z[m]=v;has=True
                if has:A.append(z)
            if A:
                A=np.array(A,dtype=np.int64)
                B=nmod_mat(len(A),n,A.ravel().tolist(),p)
                K,k=B.nullspace();rank+=n-k
                Z=np.asarray([[int(K[a,b]) for b in range(k)] for a in range(n)],dtype=np.int64)
            else:
                k=n;Z=np.eye(n,dtype=np.int64)
            if k:
                z=dict(term=j,possible_new_coupled_dimensions=k,outside_dirty_support_rows=len(row),loose_vars=[F[int(i)] for i in idx],
                       loose_kernel=Z.tolist())
                found.append(z);print(j,k,'outer constraints',len(row),flush=True)
        stats[len(F)-rank]+=1
    D=dict(prime=p,dirty_terms=sorted(I),actual_dirty_derivative_covered_rows=int(np.sum(cover)),counts=dict(stats),nonexcluded=found)
    Path('packet_313_dirty_adjacent_jacobian_screen_result.json').write_text(json.dumps(D,indent=2)+'\n')
    print(dict(stats),flush=True)
if __name__=='__main__':main()
