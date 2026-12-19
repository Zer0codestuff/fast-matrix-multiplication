"""Prepare q1+q2 exact saturation after completed tests of the two named cosets."""
from pathlib import Path
from itertools import combinations
import argparse,json,collections
from fmm_a384_dyad_dictionary_bruteforce_audit import pos

def main():
 p=argparse.ArgumentParser();p.add_argument('source',type=Path);p.add_argument('pair_proof',type=Path);p.add_argument('out',type=Path);p.add_argument('--take',type=int,default=30);a=p.parse_args();Z=json.loads(a.source.read_bytes());T=json.loads(a.pair_proof.read_bytes());Z0=json.loads(Path(Z['source']).read_bytes());Q=json.loads(Path(Z0['source']).read_bytes());u,v=map('uvw'.index,Z['pair']);S=json.loads(Path(Q['source']).read_bytes());m=S['n'][v]*S['n'][(v+1)%3];
 def dense(x):return sum(x[1]<<(j*m)for j in pos(x[0]))
 old={};R={};
 for W in Z['runs']:
  if W['status']!='complete':continue
  q=int(W['old_residue'],16);assert W['extra_dyads'];old[q]=W;R[W['candidate']]=W;
 C={};H=collections.defaultdict(list)
 for W in T['cases']:
  if W['status'] not in {'dominance','component-disjoint','complete','quotient-flattening','two-core-dimension'}:continue
  i,j=W['cosets'];A=R[i];B=R[j];q=int(A['old_residue'],16)^int(B['old_residue'],16);raw=dense(A['extra_dyads'][0])^dense(B['extra_dyads'][0]);assert q and raw;H[q].append((i,j))
  ek=old.get(q,{}).get('extra_dyads',[]);deg=sum(len([1 for p in V['extra_dyads']if p[0]==V['extra_dyads'][0][0] or p[1]==V['extra_dyads'][0][1]])==len(V['extra_dyads'])for V in (A,B));
  if q not in C:C[q]=dict(residue=hex(q),reference_matrix=hex(raw),dyads=[dict(pair=p)for p in ek],known_third=old.get(q,{}).get('candidate'),old_dyads=[len(A['extra_dyads']),len(B['extra_dyads'])],overlap=W.get('overlap',0),partial_dominance=deg)
 for x in C:C[x]['origins']=H[x]
 cand=sorted(C.values(),key=lambda x:(x['known_third'] is None,not x['overlap'],x['partial_dominance'],-min(x['old_dyads']),-len(x['origins']),x['residue']))[:a.take]
 with a.out.open('x')as f:json.dump(dict(source=Z0['source'],pair=Z['pair'],named_coset_source=str(a.source),pair_proof=str(a.pair_proof),total_complete_named_pairs=sum(map(len,H.values())),distinct_missing_class=len(H),existing_named_witnesses=sum(x in old for x in H),candidates=cand,scope='The two named cosets already excluded jointly when these are the only two allowed outside classes. The third direction q1+q2 is the missing class of the true two-dimensional extension. Reference matrices may have rank greater than one; their exact binary residue defines the coset.'),f,indent=2);f.write('\n')
 print(dict(pair=Z['pair'],named_pairs=sum(map(len,H.values())),distinct_third=len(H),third_already_known=sum(x in old for x in H),probes=len(cand)),flush=True)
if __name__=='__main__':main()
