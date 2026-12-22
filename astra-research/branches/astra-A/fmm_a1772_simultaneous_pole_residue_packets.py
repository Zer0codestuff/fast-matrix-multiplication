"""Enumerate all finite pole-packet patterns across six moving A1724 panels.
Slopes are arbitrary nonzero rationals; numerator residues and finite jets exact."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
import fmm_a1237_portal_native_shears as m
from fmm_a1724_six_parameter_shared_contact_family import make,eval as make_eval
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1238_portal_parallel_exact_rebase import dependencies
from fmm_a1245_portal_jet_rank_cleanup import tensor
def key(W):
 return sorted([i,str(v)]for i,v in W.items())
def decode(W):
 return {tuple(i) if isinstance(i,list) else i:Q(v) for i,v in W}
def polar():
 S,H=make();R=[];Z=[]
 for G in H:
    ret=[];vel=[]
    for i,W in enumerate(G['V']):
       U=[None]*3;V=[None]*3
       for j,(A,B)in enumerate(W):
          h=G['axis'][j];U[h]=A.copy();m.add(U[h],B,-1);V[h]=B
       a0=tensor([U]);d0={}
       for j in range(3):
          C=U.copy();C[j]=V[j];m.add(d0,tensor([C]),1)
       ret.append(a0 if i<3 else {})
       vel.append(d0 if i<3 else a0)
    assert not sum_(ret) # finite sum per transfer chart
    D=make_eval(S,H,[Q(0)]*6)
    assert sum_(vel)==tensor([D[i]for i in G['I']])
    R.append(ret[:3]);Z.append(vel)
 return H,R,Z
def sum_(L):
 W={}
 for X in L:m.add(W,X,1)
 return W
def main():
 H,R,Z=polar();K=[sum_([R[j][k]for k in range(3)if (a>>k)&1])for j in range(6)for a in range(8)]
 W=[list(pivots(V).values())for V in R]
 P=dependencies(sum(W,[]));both=len(P[0]);single=[len(V)for V in W]
 print('local polar dimensions',single,'total',both,flush=True)
 total=0;dist=co.Counter();examples=[];uncovered=0
 # Row dependence with all q_j≠0 iff each coordinate occurs somewhere in kernel over Q.
 # Repeated ± profiles use 0 or singleton residue only; complement merely changes slope sign.
 for A in it.product(range(4),repeat=6):
    J=[i for i in range(6)if A[i]];B=[K[8*i+(1<<(A[i]-1))]for i in J]
    if not B:continue
    U=dependencies(B,m.P)
    if len(U[0])==len(B):continue
    p,ker=dependencies(B);cover=set().union(*(W.keys()for W in ker)) if ker else set()
    if len(cover)<len(B):
       uncovered+=1;continue
    total+=1;dist[len(J)]+=1
    if len(examples)<100:examples.append([A,J,[key(x)for x in ker]])
 if both==sum(single):
    assert total==0
 obj=dict(pole_ranks=single,aggregate=both,feasible_cross_masks=total,rejected_partial_kernel=uncovered,mask_hist=dict(dist),examples=examples,
          chart_slots=[g['I']for g in H],polar=[[key(V)for V in P]for P in R],finite=[[key(V)for V in P]for P in Z])
 print('feasible',total,'hist',dict(dist),'partial kernels',uncovered,flush=True)
 with Path('FMM-A1772-simultaneous-pole-residue-packets-result.json').open('x')as file:json.dump(obj,file,indent=2)
if __name__=='__main__':main()
