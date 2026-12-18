"""Atom561, two cubic and one quadratic pole: exact carry polynomial modulo 27."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json,sys
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective,kernel
from packet_561_profile211_mod27 import tang,codes,rank1
from packet_561_profile221_mod27 import Z0
from packet_561_profile222_mod9 import pack

def main():
    Z,B,h=init();F=json.load(open('packet_561_profile332high_mod9_result.json'))['surviving']
    L,T=rank1(Z)
    eps=int(sys.argv[1]);assert eps in (9,27)
    fo=Path(f'packet_561_profile332high_{eps}_mod27.in').open('w')
    for a,F0 in enumerate(F):
        U=[np.array(y,dtype=np.int64) for y in F0['base']]
        D=[np.array(y,dtype=np.int64) for y in F0['delta']]
        S=[np.array(y,dtype=np.int64) for y in F0['extra']]
        K=np.array(F0['carry'],dtype=np.int64)
        lay,A=Z0([U]);d0=len(lay)
        ls,E0=Z0([S])
        G=[]
        for j,k,i in lay:
            v=np.eye(len(U[k]),dtype=np.int64)[i]
            M=[]
            for l in range(3):
                if l==k:continue
                V=U.copy();V[k]=v;V[l]=D[l];M.append(tensor(V))
            G.append((M[0]+M[1]).ravel())
        A=mat([*G,*A,*E0]);ii=[]
        for i,v in enumerate(A):
            if rank([*A[ii,:],v])>len(ii):ii.append(i)
        N=kernel(A.T,len(A))
        q=np.zeros(len(A),dtype=np.int64);q[ii]=coordinates(K.ravel()%3,A[ii,:]);q=bal(q)
        E1=basis(A)
        idx=[k for k in range(Z.size) if k not in E1]
        M=np.array([red(v,E1)[idx] for v in np.eye(Z.size,dtype=np.int64)])
        W=T@M%3
        R={pack(r) for r in W}|{pack(r) for r in (-W)%3}|{(0,0)}
        d=len(N)
        N=np.array([bal(v) for v in N],dtype=np.int64)
        I=np.eye(d,dtype=np.int64)
        def value(v):
            z=q+(v@N if d else 0)
            r=[g.copy() for g in U]
            for (j,k,i),v in zip(lay,z[:d0]):r[k][i]+=3*v
            DD=[g.copy() for g in D]
            for (j,k,i),v in zip(lay,z[d0:2*d0]):DD[k][i]+=3*v
            T1=np.zeros_like(Z)
            for k in range(3):
                V0=r.copy();V0[k]=DD[k];T1+=tensor(V0)
            if eps==9:
                for k,l in combinations(range(3),2):
                    V0=U.copy();V0[k]=D[k];V0[l]=D[l];T1+=9*tensor(V0)
            S0=[g.copy() for g in S]
            for (j,k,i),v in zip(ls,z[2*d0:]):S0[k][i]+=3*v
            C=Z-T1-tensor(S0)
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
        cand=set();coords={}
        for i in range(0,3**d,4096):
            J=np.arange(i,min(3**d,i+4096),dtype=np.int64)
            F1=(J[:,None]//np.array([3**k for k in range(d)],dtype=np.int64)[None,:])%3
            Q=evaluate(F1)
            for x,v in zip(J,Q):
                z=pack(v);cand.add(z);coords.setdefault(z,int(x))
        print(a,'affine dim',d,'quotient dim',len(idx),'distinct carries',len(cand),'dictionary',len(R),flush=True)
        fo.write(f'{a} {len(idx)} {len(R)} {len(cand)}\n')
        for q,w in sorted(R):fo.write(f'{q} {w}\n')
        for q,w in sorted(cand):fo.write(f'{q} {w} {coords[q,w]}\n')
        fo.flush()
    fo.close()
if __name__=='__main__':main()
