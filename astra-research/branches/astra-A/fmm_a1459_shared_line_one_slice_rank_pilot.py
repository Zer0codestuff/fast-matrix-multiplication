"""Finite-char exploratory Koszul ranks of C+e_ext ⊗ L ⊗ u, not a Q-lift claim."""
from pathlib import Path
import itertools as it,json,collections as co,math,time
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1240_pole_packet_ranks import marginal_pivots,compact
from fmm_a1451_high_degree_exact_koszul import k2
from fmm_a1454_cyclic_seven_surgery import lift_basis
from fmm_a1238_portal_parallel_exact_rebase import dependencies
def main():
 H=json.loads(Path('FMM-A1454-cyclic-seven-surgery-result.json').read_text())
 X={tuple(t):Q(v)for t,v in H['core_physical']};R=marginal_pivots(X);Z,d=compact(X);L0={i:Q(v)for i,v in H['formula'][0][2]}
 assert d==(9,9,9)
 # In all orientations, quotient by the shared line in one paired mode leaves the third marginal full.
 T=[]
 for h,g in it.permutations(range(3),2):
    k=3-h-g;L={i:L0[t]for i,t in enumerate(R[g])if t in L0};p=next(iter(L));F={}
    for t,v in Z.items():
        W={t[g]:v}
        if p in W:m.add(W,L,-v/L[p])
        for i,z in W.items():m.add(F.setdefault(t[h],{}),{(i,t[k]):z},1)
    q=len(dependencies(F.values())[0]);assert q==9
    T.append([h,g,q])
 With=[];e=(10,9,9);C=co.Counter();t0=time.monotonic();L={i:L0[t]for i,t in enumerate(R[1])if t in L0}
 for u in range(1,1<<9):
    F=Z.copy()
    for i,j in it.product(L,range(9)):
        if u>>j&1:F[9,i,j]=L[i]
    best=0
    for h,p in [(0,4),(1,4),(2,4),(0,5),(1,5),(2,5)]:
        n,_=k2(F,e,h,p);f=math.comb(e[h]-1,p);best=max(best,(n+f-1)//f)
    C[best]+=1;With.append([u,best])
 print('mod2 pilot',dict(C),'t=',round(time.monotonic()-t0,1),flush=True)
 with Path('FMM-A1459-shared-line-one-slice-rank-pilot-result.json').open('x')as file:json.dump(dict(full_margins_after_line_quotient=T,binary_pilot=With,counts=C),file,indent=2)
if __name__=='__main__':main()
