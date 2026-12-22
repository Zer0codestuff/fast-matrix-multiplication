"""Analyze the free-of-pin-traces 7×7×11 projection of the remaining 21-term core."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1426_dense_rankone_scalar_block_peeling import opts
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1240_pole_packet_ranks import commutator,koszul
from fractions import Fraction as Q
def main():
 H=next(A for A in json.loads(Path('FMM-A1429-dense-clean-completion-residuals-result.json').read_text())if A['idx']==4)
 T=readtensor(H['tensor']);E=[{int(h):[sp.Rational(z)for z in v]for h,v in W.items()}for W in H['pin_vectors']];R=[]
 for h in range(3):
    a,b=(h+1)%3,(h+2)%3
    P=[sp.Matrix([A[g]for A in E if g in A]).nullspace()for g in (a,b)]
    V=project(project(T,a,P[0]),b,P[1]);W,J=reductions(V);d=list(map(len,J))
    T0={t:Q(v)for t,v in W.items()};r,c=commutator(T0,d,20)
    print(h,'shape',d,'nnz',len(W),'LB',r,'comm',c,flush=True)
    U=next(iter(opts(W,d)),None)
    print(h,'scalar',U is not None,flush=True)
    K=[]
    if U is not None:
        for j in range(10):
            U0,L=U;V=W.copy()
            for t in it.product(*(range(len(v))for v in U0)):
                z=V.get(t,0)-sp.prod(w[i]for w,i in zip(U0,t))
                if z:V[t]=z
                else:V.pop(t,None)
            W,I=reductions(V);d=list(map(len,I));X={t:Q(v)for t,v in W.items()}
            r,c=commutator(X,d,20)
            for x in range(3):
                for p in (1,2,3,4):
                    if p<d[x]:r=max(r,koszul(X,d,x,p)[0])
            print(h,'after',j+1,'shape',d,'total bound',r+j+1,flush=True)
            K.append(dict(factors=[list(map(str,v))for v in U0],duals=[[i,list(map(str,z))]for i,z in L],projection=I,lower=r))
            if r+j+1>=15:break
            U=next(iter(opts(W,d)),None)
            if U is None:break
    R.append(dict(mode=h,projection=[[list(map(str,u))for u in M]for M in P],shape=d,peels=K,tensor=[[t,str(z)]for t,z in W.items()]))
 with Path('FMM-A1433-double-projected-eleven-slice-core-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
