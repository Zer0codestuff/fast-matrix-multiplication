"""Prioritize triples of independently known exterior directions and saturate the seventh class."""
from pathlib import Path
from itertools import combinations
import argparse,json,collections
from fmm_a384_dyad_dictionary_bruteforce_audit import pos

def main():
 p=argparse.ArgumentParser();p.add_argument('named',type=Path);p.add_argument('third',type=Path,nargs=2);p.add_argument('out',type=Path);p.add_argument('--take',type=int,default=32);a=p.parse_args();N=json.loads(a.named.read_bytes());F=json.loads(Path(N['source']).read_bytes());Z=json.loads(Path(F['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);Seed=json.loads(Path(Z['source']).read_bytes());d=Seed['n'][v]*Seed['n'][(v+1)%3];
 def dense(x):return sum(x[1]<<(j*d)for j in pos(x[0]))
 old={};R={};
 for W in N['runs']:
  assert W['status']=='complete';q=int(W['old_residue'],16);assert W['extra_dyads'];old[q]=W['extra_dyads'];R[W['candidate']]=W;
 for f in a.third:
  Q=json.loads(f.read_bytes());
  for W in Q['runs']:
   assert W['status']=='complete';q=int(W['old_residue'],16);assert q not in old;old[q]=W['extra_dyads']
 C={};H=collections.defaultdict(list);samples=[]
 for I in combinations(sorted(R),3):
  V=[int(R[i]['old_residue'],16)for i in I];assert all(V)and len(set(V))==3;n=sum(a^b!=c for a,b,c in [(V[0],V[1],V[2])]);assert n
  q=V[0]^V[1]^V[2];raw=dense(R[I[0]]['extra_dyads'][0])^dense(R[I[1]]['extra_dyads'][0])^dense(R[I[2]]['extra_dyads'][0]);assert q and raw;pieces=[old[a^b]for a,b in combinations(V,2)];
  score=sum(bool(d)for d in pieces);l0=sum(len(d)for d in pieces);H[q].append(I);item=dict(residue=hex(q),reference_matrix=hex(raw),dyads=[dict(pair=p)for p in old.get(q,[])],already_known=q in old,original_sizes=[len(R[i]['extra_dyads'])for i in I],pair_sizes=list(map(len,pieces)),originals=I,richness=score,pair_dyads=l0)
  if q not in C or (score,l0)>(C[q]['richness'],C[q]['pair_dyads']):C[q]=item
 for q,item in C.items():item['origins']=H[q]
 cand=sorted(C.values(),key=lambda x:(-x['richness'],-x['pair_dyads'],-sum(x['original_sizes']),-len(x['origins']),x['residue']))[:a.take]
 with a.out.open('x')as f:json.dump(dict(source=F['source'],pair=Z['pair'],named_source=str(a.named),pair_sum_sources=list(map(str,a.third)),triple_count=sum(map(len,H.values())),distinct_seventh=len(H),previously_seen=sum(x in old for x in H),candidates=cand,scope='For any three distinct nominated directions, their binary grades are independent (none is the pair sum of two others). Six of seven nonzero affine classes already saturated. Enumerate the seventh q1+q2+q3 by its exact reference matrix and then test the resulting full three-dimensional extension.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],seventh_distinct=len(H),previously_seen=sum(x in old for x in H),probes=len(cand),richness=[(q['richness'],q['pair_dyads'])for q in cand[:10]]),flush=True)
if __name__=='__main__':main()
