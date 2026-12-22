"""Use the fixed residual marginal of codimension one to derive rank-one quotients."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fmm_a1380_odd_saturation_cyclic_profile_csp import tables
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1334_independent_spectral_pin_replay import readtensor,reductions
def main():
 H=json.loads(Path('FMM-A1376-two-plus-core-scalar-structures-result.json').read_text())[0];T=readtensor(H['residual']);S=tables()
 J=json.loads(Path('FMM-A1383-pair-pin-flattening-kernel-constraints-result.json').read_text());R=[]
 for A in J['classes']:
    k=A['absent'];E=[[(h,i)for h,i in A0]for j,A0 in enumerate(J['edges'])if j!=k]
    Q=[sp.Matrix([[sp.Rational(z)for z in row]for row in U['space']])for U in A['spaces']]
    P=[];d=[];F=[]
    for h in range(3):
        V=[list(Q[h]*sp.Matrix(S[h][i][0]))for W in E for g,i in W if g==h]
        N=sp.Matrix(V);r=N.rank()
        assert r<=1
        L=N.nullspace();P.append([Q[h].T*l for l in L]);d.append(Q[h].rows)
        F.append(dict(pin_image=r,annihilator=[list(map(str,v))for v in L]))
    # Any two pin projections kill all reserved products, even if they are only a subset of exact six.
    C=[]
    for a,b in it.combinations(range(3),2):
        c=3-a-b;W=T.copy()
        for h in range(3):
            B=P[h]if h in (a,b)else [Q[h][i,:].T for i in range(Q[h].rows)]
            W=project(W,h,B)
        _,D=reductions(W);shape=list(map(len,D))
        print(k,'pair',a,b,'shape',shape,'raw',W,flush=True)
        C.append(dict(kill=[a,b],shape=shape,tensor=[[t,str(z)]for t,z in W.items()]))
    R.append(dict(absent=k,modes=F,quotients=C))
 with Path('FMM-A1387-one-slack-three-way-quotient-result.json').open('x')as file:json.dump(R,file,indent=2)
if __name__=='__main__':main()
