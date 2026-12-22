"""Verify outer quotient vanishings and the pin-aligned fixed kernel charts."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text());A=next(z for z in J['classes']if z['absent']==-1)
 Q=[sp.Matrix([[sp.Rational(z)for z in row]for row in U['space']])for U in A['spaces']]
 B=[sp.Matrix([u for u,*v in W])for W in S];N=[W.nullspace()for W in B]
 P=[];F=[]
 for h in range(3):
    K=B[h]*Q[h].T;assert K.rank()==1
    P.append([Q[h].T*z for z in K.nullspace()]);assert len(P[-1])==2
    assert all(not any(B[h]*z)for z in P[-1])
    v=next(r for r in K.tolist()if any(r));f=next(a for a in v if a);v=[a/f for a in v]
    F.append(dict(h=h,pin_over_L=list(map(str,v)),aligned_kernel=[list(map(str,k))for k in P[-1]]))
 D=[]
 for a,b in it.permutations(range(3),2):
    Q0=project(project(T,a,P[a]),b,N[b])
    assert not Q0;D.append([a,b])
 print('verified pairwise vanishings',D,flush=True)
 with Path('FMM-A1388-outer-kernel-alignment-certificate-result.json').open('x')as file:
    json.dump(dict(aligned=F,zero_projections=D),file,indent=2)
if __name__=='__main__':main()
