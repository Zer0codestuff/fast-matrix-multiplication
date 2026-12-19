"""Search common annihilators choosing either factor of each nuisance pair."""
from pathlib import Path
from itertools import product,combinations
from time import perf_counter
from random import Random
from math import comb
import json,sys
import numpy as np
import sympy as s
from flint import nmod_mat
from E36_odd_edge_defect_abstract import abstract
from koszul_collision_packet_bounds import koszul,P

def run(cut):
 J={11,12,13,14,17,18,19,20};K=sorted(set(range(21))-J);n=len(K);E=[];F=[];H=[];G=[]
 p=Path(__file__).resolve().parent
 for w,*A in abstract():
    z=[(i,j) for i,a in enumerate(A) for j in J if a[j]];a=np.array(A).astype(np.int64);a[0]*=int(w)
    if not z:E.append(a);continue
    i,j=z[0]
    if i:continue
    F.append(a[1,K]);H.append(a[2,K]);G.append(j)
 R=[];step=perf_counter();rng=Random(7058081);best=33;T=abstract()
 for n0 in range(8,cut-1,-1):
    done=set()
    count=0
    for ids in combinations(range(8),n0):
      js={G[i] for i in ids};k0=sorted(set(range(21))-js);nx=len(k0)
      for e in product((0,1),repeat=n0):
        Q=sorted(set(tuple((F if b==0 else H)[i]) for i,b in zip(ids,e)));q0=tuple(Q)
        if (ids,q0) in done:continue
        done.add((ids,q0));Y=np.array(Q,dtype=np.int64);L=np.zeros((len(Q),nx),dtype=np.int64)
        L[:,[k0.index(i) for i in K]]=Y
        y0,r=nmod_mat(L.tolist(),P).nullspace();Z0=np.array(y0.tolist(),dtype=np.int64)[:,:r];N=np.zeros((21,r),dtype=np.int64);N[k0,:]=Z0
        A=[];z=np.zeros((r,r,r),dtype=np.int64)
        for w,*U in T:
            h=[np.array(a)@N%P for a in U]
            if all(any(a) for a in h):z=(z+int(w)*np.multiply.outer(np.multiply.outer(h[0],h[1])%P,h[2]))%P;A.append(h)
        upper=3*n0+len(A)
        if upper<=best:continue
        for k in (1,2,3):
            v=2*k+1;D=comb(v-1,k)
            if v>r or 3*n0+(r*comb(v,k)+D-1)//D<=best:continue
            for i in range(2 if k<=2 else 1):
                W=np.array([[rng.randrange(P) for _ in range(r)] for __ in range(v)],dtype=np.int64);B=(W@z.reshape(r,-1)%P).reshape(v,r,r);a=nmod_mat(koszul(B,k).tolist(),P).rank();lower=3*n0+(a+D-1)//D
                if lower<=best:continue
                # Explicit rational lifting of modular projector columns is possible if chosen ranks agree.
                exact=s.Matrix(L.tolist());assert exact.rank()==nx-r;W0=[i for i in range(nx) if i not in exact.rref()[1]];Ex=s.Matrix.hstack(*exact.nullspace());coef=s.Matrix([[int(Z0[i,j]) for j in range(r)] for i in W0]);E0=Ex*coef;assert exact*E0==s.zeros(len(Q),r)
                lift=lambda x:int(x.p)*pow(int(x.q),-1,P)%P;assert np.array_equal(np.array(E0.applyfunc(lift).tolist(),dtype=np.int64),Z0)
                best=lower;out=dict(substituted=[G[i] for i in ids],choose=e,annihilator=L.tolist(),exact_projection=[[str(t) for t in row] for row in E0.tolist()],mode_index=k0,keep=r,n=v,p=k,matrix_rank=a,rank_one_bound=D,total_lower=lower,projection=W.tolist());R.append(out)
                print('new',lower,'subs',n0,'wedge',k,'Koszul',a,'mod',D,'secs',round(perf_counter()-step,1),flush=True);(p/'E36-odd-universal-edge-defect-choose-subs-bound.json').write_text(json.dumps(dict(highest=best,prime=P,record=R),indent=2)+'\n')
                if best>=36:return
      count+=1
    print('all',count,'substitution sets size',n0,'condition classes',len(done),'best',best,'sec',round(perf_counter()-step,1),flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
