"""Atom 561: two cancelling cubic poles and a quadratic pole, first full carry."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
import numpy as np
from packet_561_three_dirty import init,basis,rank,red,mat,bal,tensor,coordinates,projective
from packet_561_profile211_mod27 import tang
from packet_561_profile221_mod27 import Z0
from packet_18_two_high_inside_helper_screen import quotient_map

def normalize(U):
    return [bal(mat(v)*next(int(q) for q in mat(v) if q)) for v in U]
def axis_pair(k):return (k+1)%3,(k+2)%3
def main():
    Z,B,h=init();sh=Z.shape
    a,b,c=np.argwhere(Z%3)[0]
    w=int(Z[a,b,c])%3
    F0=list(map(bal,[Z[:,b,c]%3,Z[a,:,c]*w%3,Z[a,b,:]*w%3]))
    H0=mat(tensor(F0));assert not ((Z-tensor(F0))%3).any()
    L=[list(projective(k)) for k in sh];F1=normalize(F0)
    cancel=json.load(open('packet_561_profile222_mod9_result.json'))['surviving']
    can=[normalize([np.asarray(v,dtype=np.int64) for v in x['residues'][1]]) for x in cancel if x['origin']=='cancel']
    seen=set();cases=Counter();out=[]
    for a0,b0,c0 in product(*L):
        V=list(map(bal,(a0,b0,c0)))
        share=[k for k in range(3) if np.array_equal(V[k],F1[k])]
        if not share:continue
        for sign in (-1,1):
            S=[V[0],V[1],sign*V[2]]
            R=mat(H0-tensor(S))
            exts=[]
            if not R.any():
                exts=can
            elif len(share)>=2:
                p0,q0,r0=np.argwhere(R)[0];u=int(R[p0,q0,r0])
                Y=normalize([R[:,q0,r0],R[p0,:,r0]*u%3,R[p0,q0,:]*u%3])
                for k in range(3):
                    for z in L[k]:
                        W=Y.copy();W[k]=bal(z)
                        exts.append(W)
            else:
                k=share[0];j,l=axis_pair(k)
                u=int(np.flatnonzero(V[k])[0])
                G=np.moveaxis(R,[k,j,l],[0,1,2])[u,:,:]
                assert rank(G)==2
                A=np.array(list(basis(G.T).values()),dtype=np.int64)
                C=np.array(list(basis(G).values()),dtype=np.int64)
                for x,y in product(projective(2),repeat=2):
                    a0=normalize([mat(x)@A%3])[0];b0=normalize([mat(y)@C%3])[0]
                    if (quotient_map(a0)@G@quotient_map(b0).T%3).any():continue
                    W=V.copy();W[j]=a0;W[l]=b0
                    exts.append(W)
            for U in exts:
                tag=(tuple(tuple(int(u) for u in x) for x in S),tuple(tuple(int(u) for u in x) for x in U))
                if tag in seen:continue
                seen.add(tag);cases['base_pairs']+=1
                lay,A=Z0([U])
                E=basis(A);assert len(E)==len(lay)
                if red(R.ravel(),E).any():continue
                q=coordinates(R.ravel(),A)
                d=[np.zeros(len(g),dtype=np.int64) for g in U]
                for (j,k,l),v in zip(lay,bal(q)):d[k][l]=v
                T0=np.zeros_like(Z)
                for j0 in range(3):
                    V0=U.copy();V0[j0]=d[j0];T0+=3*tensor(V0)
                assert not (T0%3).any()
                K=Z-T0//3-tensor(S);assert not (K%3).any()
                K=K//3
                Gi=[]
                for j,k,i in lay:
                    v=np.eye(len(U[k]),dtype=np.int64)[i]
                    M=[]
                    for l in range(3):
                        if l==k:continue
                        V0=U.copy();V0[k]=v;V0[l]=d[l];M.append(tensor(V0))
                    Gi.append((M[0]+M[1]).ravel())
                E1=basis(mat([*A,*Gi,*tang(S)]))
                if red(K.ravel(),E1).any():continue
                cases['passes_mod9']+=1
                out.append(dict(base=[u.tolist() for u in U],delta=[u.tolist() for u in d],extra=[u.tolist() for u in S],carry=K.tolist()))
                if len(out)<=30:print('passes',len(out),'shared modes',share,'tangent rank',len(E1),flush=True)
    Path('packet_561_profile332high_mod9_result.json').write_text(json.dumps(dict(sha=h,stats=dict(cases),surviving=out),indent=2,default=lambda u:int(u))+'\n')
    print(dict(cases),flush=True)
if __name__=='__main__':main()
