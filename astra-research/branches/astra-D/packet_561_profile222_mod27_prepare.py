"""Generate exact projected second carries via a quadratic polynomial on all first lifts."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective,kernel
from packet_561_profile211_mod27 import tang,codes,rank1
from packet_561_profile221_mod27 import Z0
from packet_561_profile222_mod9 import pack

def main():
    Z,B,h=init();F=json.load(open('packet_561_profile222_mod9_result.json'))['surviving']
    L,T=rank1(Z);stats=Counter();out=[]
    fo=Path('packet_561_profile222_mod27.in').open('w')
    for a,F0 in enumerate(F):
        U=[[np.array(y,dtype=np.int64) for y in t] for t in F0['residues']]
        K=np.array(F0['first_carry'],dtype=np.int64)
        lay,A=Z0(U)
        E=basis(A);ii=[]
        for i,v in enumerate(A):
            if rank([*A[ii,:],v])>len(ii):ii.append(i)
        N=kernel(A.T,len(A))
        q=np.zeros(len(A),dtype=np.int64);q[ii]=coordinates(K.ravel()%3,A[ii,:]);q=bal(q)
        A0=np.array([v.copy() for t in U for v in []],dtype=np.int64)
        Aint=[]
        for j,k,i in lay:
            X=U[j].copy();X[k]=np.eye(len(X[k]),dtype=np.int64)[i]
            Aint.append(tensor(X).ravel())
        Aint=np.array(Aint,dtype=np.int64)
        idx=[k for k in range(Z.size) if k not in E]
        M=np.array([red(v,E)[idx] for v in np.eye(Z.size,dtype=np.int64)])
        W=T@M%3
        R={pack(r) for r in W}|{pack(r) for r in (-W)%3}|{(0,0)}
        d=len(N)
        N=np.array([bal(v) for v in N],dtype=np.int64)
        I=np.eye(d,dtype=np.int64)
        def value(v):
            z=q+(v@N if d else 0)
            X=[[x.copy() for x in t] for t in U]
            for (j,k,i),w in zip(lay,z):X[j][k][i]+=3*w
            C=Z-sum(tensor(t) for t in X)
            assert not (C%9).any()
            return C.ravel()//9%3@M%3
        y0=value(np.zeros(d,dtype=np.int64))
        lin=[];sqs=[]
        for x in I:
            v=value(x);w=value(-x)
            lin.append((v-w)*2%3);sqs.append((v+w-2*y0)*2%3)
        cross=[];p0=[];p1=[]
        for i,j in combinations(range(d),2):
            v=value(I[i]+I[j])
            cross.append((v-y0-lin[i]-lin[j]-sqs[i]-sqs[j])%3)
            p0.append(i);p1.append(j)
        lin=np.array(lin,dtype=np.int64).reshape(d,len(y0))
        sqs=np.array(sqs,dtype=np.int64).reshape(d,len(y0))
        cross=np.array(cross,dtype=np.int64).reshape(len(p0),len(y0))
        def evaluate(z):
            return (y0+z@lin+(z*z%3)@sqs+(z[:,p0]*z[:,p1]%3)@cross)%3
        for z in [np.ones(d,dtype=np.int64),np.arange(d,dtype=np.int64)%3,-np.ones(d,dtype=np.int64)]:
            assert np.array_equal(evaluate(z.reshape(1,d))[0],value(z))
        # Deduplicate projected carries, and save one witness coordinate tuple per class.
        cand=set();coords={}
        for i in range(0,3**d,4096):
            J=np.arange(i,min(3**d,i+4096),dtype=np.int64)
            F1=(J[:,None]//np.array([3**k for k in range(d)],dtype=np.int64)[None,:])%3
            Q=evaluate(F1)
            for x,v in zip(J,Q):
                z=pack(v);cand.add(z);coords.setdefault(z,int(x))
        print(a,F0['origin'],'affine dim',d,'quotient dim',len(idx),'distinct carries',len(cand),'dictionary',len(R),flush=True)
        fo.write(f'{a} {len(idx)} {len(R)} {len(cand)}\n')
        for q,w in sorted(R):fo.write(f'{q} {w}\n')
        for q,w in sorted(cand):fo.write(f'{q} {w} {coords[q,w]}\n')
        fo.flush()
    fo.close()
if __name__=='__main__':main()
