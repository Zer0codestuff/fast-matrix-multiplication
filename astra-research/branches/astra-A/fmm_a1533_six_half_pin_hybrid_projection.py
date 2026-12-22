"""All projection allocations killing the six disjoint half-pins."""
from pathlib import Path
import itertools as it,json
import sympy as sp
from fractions import Fraction as Q
from fmm_a1527_exact_completion_coordinates import exact
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1451_high_degree_exact_koszul import k2

def main():
    T=exact();T.pop((9,9,9));R=[]
    for D in json.loads(Path('FMM-A1532-L-quotient-half-spectral-pins-result.json').read_text()):
        h=D['held'];a,b=(h+1)%3,(h+2)%3
        H=[]
        for label,g in (('right',a),('left',b)):
            for u,v in D['half'][label]:H.append({h:list(map(sp.Rational,u)),g:list(map(sp.Rational,v))})
        Y=[]
        for I in it.product(range(2),repeat=6):
            Z={t:v for t,v in T.items()if t[h]!=8};d=[9]*3;d[h]=8;rows=[[]for h0 in range(3)]
            for p,k in zip(H,I):
                h0=sorted(p)[k];rows[h0].append(p[h0])
            for h0,W in enumerate(rows):
                if W:Z=project(Z,h0,sp.Matrix(W).nullspace())
            W,d=compact({t:Q(v)for t,v in Z.items()});r,c=commutator(W,d,7)
            K=[]
            if r<7:
                for h0 in range(3):
                    for z in range(1,d[h0]-1):
                        l,N=koszul(W,d,h0,z);K.append([h0,z,l,N]);r=max(r,l)
                        if r>=7:break
                    if r>=7:break
            Y.append(dict(I=I,lb=r,d=d,comm=c,koszul=K))
        R.append(dict(axis=h,all=Y))
        print(h,'best',max(z['lb']for z in Y),'counts',[(k,sum(z['lb']==k for z in Y))for k in range(3,10)],flush=True)
    with Path('FMM-A1533-L-quotient-six-half-pin-projector-result.json').open('x')as file:json.dump(R,file)
if __name__=='__main__':main()
