"""Known Koszul submatrices after eight independent slices in each mode."""
from pathlib import Path
from itertools import product
from time import perf_counter
from random import Random
from math import comb
import json
import numpy as np
import sympy as s
from flint import nmod_mat
from E36_odd_edge_defect_abstract import abstract
from koszul_collision_packet_bounds import koszul,P

def run():
 p=Path(__file__).resolve().parent;T=abstract();J={11,12,13,14,17,18,19,20};K=sorted(set(range(21))-J);n=len(K);E=[];F=[];H=[]
 for w,*A in T:
    z=[(i,j) for i,a in enumerate(A) for j in J if a[j]];a=np.array(A)[:,K].astype(np.int64);a[0]*=int(w)
    if not z:E.append(a);continue
    i,_=z[0]
    if i:continue
    F.append(a[1]);H.append(a[2])
 bases=lambda X:s.Matrix(np.array(X).T.tolist()).columnspace();F=bases(F);H=bases(H);c=len(F)
 D=s.Matrix.hstack(*F,*H);a=[sum((v[i]*F[i] for i in range(c)),s.zeros(n,1)) for v in D.nullspace()];b=[*a];f=len(a)
 def extend(a,F):
    z=[*a]
    for h in F:
        if s.Matrix.hstack(*z,h).rank()>len(z):z.append(h)
    return z
 a=extend(a,F);b=extend(b,H);V=extend(a+b[f:],[s.eye(n)[:,i] for i in range(n)]);fA=list(range(c));hA=list(range(f))+list(range(c,len(a)+len(b)-f));print('F',fA,'H',hA,flush=True)
 z=s.Matrix.hstack(*V).inv();R=np.array([[int(v.p)*pow(int(v.q),-1,P)%P for v in q] for q in z.tolist()],dtype=np.int64);S=np.zeros((n,n,n),dtype=np.int64)
 for h in E:
    x,y,z0=(R@u%P for u in h);S=(S+np.multiply.outer(np.multiply.outer(x,y)%P,z0))%P
 # Eliminate nuisance from the C-axis shifts by projecting away F in A.
 cls=lambda i: (int(i in fA),int(i in hA));t=sorted(set(cls(i) for i in range(n)));I={q:[i for i in range(n) if cls(i)==q] for q in t};U=[];K=list(range(c,n));S=S[K];rng=Random(7058081);start=perf_counter();best=0
 for k in range(1,5):
    m=2*k+1;r=comb(m-1,k)
    for it in range(8 if k<4 else 1):
        W=np.array([[rng.randrange(P) for _ in K] for _ in range(m)],dtype=np.int64);A=(W@S.reshape(len(K),-1)%P).reshape(m,n,n)
        H=koszul(A,k).reshape(comb(m,k+1),n,comb(m,k),n)
        for b in product((0,1),repeat=len(t)):
            if not any(b):continue
            v=[g for q,i in zip(t,b) if i for g in I[q]];u=[g for q in t if all(not (q[0] and x[1] or q[1] and x[0]) for x,j in zip(t,b) if j) for g in I[q]]
            if not u:continue
            B=H[:,u,:,:][:,:,:,v].reshape(comb(m,k+1)*len(u),comb(m,k)*len(v));g=nmod_mat(B.tolist(),P).rank();L=(g+r-1)//r
            if g/r>best:
                U.append(dict(n=m,p=k,rank=g,rank_one_bound=r,lower=L,row=u,col=v,projection=W.tolist()));best=g/r
                print(m,k,it,'rank',g,'div',r,'lower',L,'row',u,'col',v,'secs',round(perf_counter()-start,1),flush=True);(p/'E36-odd-universal-edge-defect-robust-scout.json').write_text(json.dumps(dict(known_lower=24+max(x['lower'] for x in U),basis=z.tolist().__str__(),trials=U),indent=2)+'\n')
            if L>10:return
if __name__=='__main__':run()
