"""Enumerate certificates using only *opposite* slice dimensions for A1435 projection losses."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
import fmm_a1237_portal_native_shears as m
from fmm_a1239_portal_laurent_pole_packets import addatom
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import reductions
def main():
 H=json.loads(Path('FMM-A1435-disjoint-marginal-losses-final-core-result.json').read_text())
 A,B,D=map(H.get,('small','large','extra'));S=m.evaluation(m.A['base'])
 T={};U={}
 for i in B:addatom(T,S[i])
 for i in A:addatom(U,S[i])
 T={t:sp.Rational(v)for t,v in T.items()};U={t:sp.Rational(v)for t,v in U.items()}
 dim=lambda X:list(map(len,reductions(X)[1]))
 d=dim(T);u=dim(U);R=[];C=co.Counter();best=-1
 Q={}
 for h in range(3):
    for k in range(1,len(D)+1):
        for J in it.combinations(D,k):
            Q[h,J]=sp.Matrix([[sp.Rational(S[i][h].get(j,0))for j in range(36)]for i in J]).nullspace()
 cache={():d}
 def dims(K,X):
    if K not in cache:cache[K]=dim(X)
    return cache[K]
 for z in it.product(range(3),repeat=len(D)):
    K=[(h,tuple(i for i,v in zip(D,z)if v==h))for h in range(3)]
    K=[k for k in K if k[1]]
    X0=U
    for h,I in K:X0=project(X0,h,Q[h,I])
    if dim(X0)!=u:C['lower_subcore_loss']+=1;continue
    for L in it.permutations(K):
        X=T;d0=d;lb=0;rows=[]
        for i,k in enumerate(L):
            h,J=k;X=project(X,h,Q[k]);d1=dims(tuple(sorted(L[:i+1])),X)
            q=max(d0[z]-d1[z]for z in range(3)if z!=h)
            rows.append([h,J,d0,d1,q]);lb+=q;d0=d1
        assert X==X0
        C[lb]+=1
        if lb>=best:
            if lb>best:R=[];best=lb
            R.append(rows)
 print('best valid charges',best,'counts',dict(C),'sample',R[:3],flush=True)
 with Path('FMM-A1450-valid-cross-margin-projection-charges-result.json').open('x')as file:json.dump(dict(best=best,count=dict(C),witness=R),file,indent=2)
if __name__=='__main__':main()
