"""Linear consistency of simultaneous deficient residual marginals for each pin set."""
from pathlib import Path
import itertools as it,json,collections as co
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fractions import Fraction as Q

def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text())
 E0=[{h:sp.Matrix(S[h][i][0])for h,i in W}for W in J['edges']];R=[]
 for A in J['classes']:
    k=A['absent'];E=[a for i,a in enumerate(E0)if i!=k]
    L=[sp.Matrix([[sp.Rational(z)for z in row]for row in W['space']])for W in A['spaces']]
    P=[]
    for i,Z in enumerate(E):
        h=next(h for h in range(3)if h not in Z)
        for k0 in range(9):
            V=[list(Z[g])if g in Z else [int(j==k0)for j in range(9)]for g in range(3)]
            P.append({t:sp.prod(V[g][i]for g,i in enumerate(t))for t in it.product(*(list(j for j,z in enumerate(u)if z)for u in V))})
    M=[];O=[]
    for h in range(3):
        W=[L[h][i,:].T for i in range(L[h].rows)]
        E1=[project(A,h,W)for A in [*P,T]];I=sorted(set().union(*(A.keys()for A in E1)))
        M.append([[A.get(t,0)for A in E1]for t in I]);O.append(I)
    Q0=[]
    for n in range(1,8):
        hset=[h for h in range(3)if n>>h&1]
        rows=[(h,i)for h in hset for i in range(len(M[h]))]
        data=[[Q(z)for z in M[h][i]]for h,i in rows]
        W=[{i:z for i,z in enumerate(V[:-1])if z}for V in data]
        D,C=dependencies(W);bad=None
        for R0 in C:
            p=sum(q*data[i][-1]for i,q in R0.items())
            if not p:continue
            bad=[[[rows[i][0],list(O[rows[i][0]][rows[i][1]])],str(q)]for i,q in R0.items()]
            assert all(sum(q*data[i][j]for i,q in R0.items())==0 for j in range(len(P)))
            print('case',k,'deficiencies',hset,'INCONSISTENT', len(bad),'delta',str(p),flush=True)
            break
        if bad is None:print('case',k,'deficiencies',hset,'compatible, vars',len(P)-len(D),flush=True)
        Q0.append(dict(deficient=hset,consistent=bad is None,free=None if bad else len(P)-len(D),
                       row_dependency=bad,delta=None if bad is None else str(p)))
    R.append(dict(absent=k,modes=Q0))
 with Path('FMM-A1399-joint-deficiency-consistency-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
