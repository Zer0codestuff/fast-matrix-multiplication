"""A2004. Exact two-neighbor stopping shell of the newer A2000 aligned packet.
Complementary charts used differently, but each proof only makes one cut."""
from pathlib import Path
import collections as co,itertools as it,json
from fmm_a1776_external_anchor_stopping_sets import frame
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1277_exact_pole_lines_rankdrop_and_contact import pivots,residue
from fmm_a1237_portal_native_shears import ray
from fmm_a1245_portal_jet_rank_cleanup import tensor
from fmm_a2003_aligned_packet_single_neighbors import reduce,lower

def main():
 S,*_=frame()
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));A,B=([[decode(w)for w in f]for f in Z[k]]for k in('core_original','core_new'))
 assert tensor(A)==tensor(B);O=[]
 I=[i for i in range(len(S))if i not in set(Z['moved_old'])]
 K=[pivots(t[h]for t in A)for h in range(3)]
 for h in range(3):
  assert len(pivots(t[h]for t in B))==len(K[h]) and all(not residue(t[h],K[h])for t in B)
 V=[[residue(S[i][h],K[h])for h in range(3)]for i in I]
 V0=[[ray(v)if v else ()for v in R]for R in V]
 stats=co.Counter()
 for i,j in it.combinations(range(len(I)),2):
  u,v=V0[i],V0[j]
  W=[[h for h,(x,y)in enumerate(zip(a,b))if x and x!=y]for a,b in [(u,v),(v,u)]]
  if max(map(len,W))>=2:
   stats['direct clean charge']+=1;continue
  C=[]
  for F in (A,B):
   F=F+[S[I[i]],S[I[j]]];J,H,G=reduce(F)
   data=[lower(F,g)for g in G]
   if sum(len(g)>max(w[1])+2 for g,w in zip(G,data))<=1:z=len(H)+sum(w[0]for w in data)
   else:z=len(H)+max(w[0]for w in data)
   C.append(dict(bound=z,walk=H,groups=G,rank_data=data))
   if z>=25:break
  q=max(t['bound']for t in C)
  O.append(dict(extra=[I[i],I[j]],lower=q,actual=C));stats[f'other {q}']+=1
  if q<25:print(I[i],I[j],q,[(len(t['walk']),[x[1]for x in t['rank_data']])for t in C],flush=True)
 assert sum(stats.values())==8385
 print(dict(stats),flush=True)
 with open('FMM-A2004-aligned-23-pair-neighbor-frontier-result.json','x')as file:json.dump(dict(tally=stats,cases=O),file,indent=2)
if __name__=='__main__':main()
