"""A2003. Both actual 23 representations may be used for lower bounds
on the same common outside anchor. Exact unit-two-pin and Koszul closures."""
from pathlib import Path
import collections as co,itertools as it,json
from fractions import Fraction as Q
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a1240_pole_packet_ranks import compact,commutator,koszul
from fmm_a1814_triple_anchor_localization import direct_groups

def reduce(F):
  J=list(range(len(F)));walk=[]
  while True:
   choice=None
   for i in J:
    # Peer ranks verified on actual physical factor columns.
    A=[h for h in range(3)if residue(F[i][h],pivots(F[j][h]for j in J if j!=i))]
    if len(A)>=2:choice=(i,A[:2]);break
   if choice is None:break
   i,H=choice;J.remove(i);walk.append([i,H])
  G=direct_groups(F,[[i]for i in J]);return J,walk,G

def lower(F,g):
  T,d=compact(tensor([F[i]for i in g]));ran=[]
  z=max(d);test=('flat',None)
  # Small-mode exact-array modular unit minors only as rigorous lower bounds.
  for h in sorted(range(3),key=lambda j:d[j]):
   for p in (1,2,3):
    if p>=d[h]or __import__('math').comb(d[h],p)*d[(h+1)%3]>950:continue
    q,k=koszul(T,d,h,p);ran.append([h,p,q,k])
    if q>z:z=q;test=('wedge',[h,p,k])
    if z>=len(g):break
   if z>=len(g):break
  if z<len(g):
   u,v=commutator(T,d,len(g))
   if u>z:z=u;test=('commutator',v)
  return [z,d,test]

def main():
 S,*_=frame()
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));A,B=([[decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new'))
 assert tensor(A)==tensor(B);O=[]
 I=[i for i in range(len(S))if i not in set(Z['moved_old'])]
 K=[ [pivots(t[h]for t in C)for h in range(3)]for C in (A,B)]
 stats=co.Counter()
 for i in I:
  L=[sum(bool(residue(S[i][h],P[h]))for h in range(3))for P in K]
  if max(L)>=2:stats['direct clean charge']+=1;O.append(dict(extra=i,direct=L));continue
  C=[]
  for F in (A,B):
   F=F+[S[i]];J,H,G=reduce(F)
   data=[lower(F,g)for g in G]
   # Known exact component additive if all but at most one satisfy BPR by
   # the actual native upper. Exact marginal dimension from a full-rank
   # diagonal slice bank (=rank) or compact tensor.
   if sum(len(g)>max(w[1])+2 for g,w in zip(G,data))<=1:
    z=len(H)+sum(w[0]for w in data)
   else:z=len(H)+max(w[0]for w in data)
   C.append(dict(bound=z,walk=H,groups=G,rank_data=data))
  q=max(t['bound']for t in C)
  O.append(dict(extra=i,lower=q,actual=C));stats[f'other {q}']+=1
  print(i,L,q,[(len(t['walk']),[x[1]for x in t['rank_data']])for t in C],flush=True)
 print(dict(stats),flush=True)
 with open('FMM-A2003-aligned-23-single-neighbor-frontier-result.json','x')as file:json.dump(dict(tally=stats,cases=O),file,indent=2)
if __name__=='__main__':main()
