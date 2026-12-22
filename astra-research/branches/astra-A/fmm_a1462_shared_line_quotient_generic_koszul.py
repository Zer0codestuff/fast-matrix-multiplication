"""Reproducible modular certificate hunt for rank >=14 of the exact one-line quotient."""
from pathlib import Path
import itertools as it,json,collections as co,random,time,math
from fractions import Fraction as Q
import sympy as sp
from fmm_a1240_pole_packet_ranks import compact,koszul
from fmm_a1385_joint_six_cycle_pair_quotient_geometry import project
from fmm_a1451_high_degree_exact_koszul import k2
import fmm_a1237_portal_native_shears as m
def main():
 H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 X={tuple(t):sp.Rational(v)for t,v in H['core_physical']};L0={i:sp.Rational(v)for i,v in H['formula'][0][2]}
 B=sp.Matrix([[L0.get(i,0)for i in range(36)]]).nullspace()
 Z,d=compact({t:Q(v)for t,v in project(X,1,B).items()});assert d==(9,8,9)
 r=random.Random(1462);seen=co.Counter();out=[];t0=time.monotonic();best=0
 for n in (5,7,3,6,8,4,9):
    for p in ( [(n-1)//2] if n%2 else [n//2-1,n//2] ):
      for h in range(3):
        if n>d[h]:continue
        for it0 in range(35 if n<9 else 1):
            if time.monotonic()-t0>110:break
            P=[[r.randrange(-1,2)for i in range(d[h])]for j in range(n)]if n<d[h]else [[int(i==j)for i in range(d[h])]for j in range(n)]
            if sp.Matrix(P).rank()!=n:continue
            R={};d0=list(d);d0[h]=n
            for t,v in Z.items():
                for j,q in enumerate(P):
                    if q[t[h]]:m.add(R,{(*t[:h],j,*t[h+1:]):v},q[t[h]])
            rank0,_=k2(R,d0,h,p);f=math.comb(n-1,p)
            rr=(rank0+f-1)//f
            if rr<14 and (n<=6 or it0<3) and time.monotonic()-t0<110:
                rr,rank0=koszul(R,d0,h,p)
            seen[(n,h,p,rr)]+=1
            q=Q(rank0,f)
            if q>best:
                best=q;U=dict(projection=P,shape=d0,axis=h,deg=p,rat=str(q),rank=rank0,atom=f,lb=rr)
                out.append(U);print('new',U,flush=True)
            if rr>=14:break
        if best>13 or time.monotonic()-t0>110:break
      if best>13 or time.monotonic()-t0>110:break
    if best>13 or time.monotonic()-t0>110:break
 print('tallies',seen,flush=True)
 with Path('FMM-A1462-shared-line-quotient-generic-koszul-result.json').open('x')as file:json.dump(dict(best=str(best),best_steps=out,tally=list(seen.items())),file,indent=2)
if __name__=='__main__':main()
