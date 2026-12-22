"""Exact binary one-anchor closure needed by the two-anchor theorem."""
import json
from pathlib import Path
from fmm_a2017_KW25_binary_pin_frontier import enc,basis,rem,pin
from fmm_a2018_KW25_binary_full_shell import tensor,compact,check
from fmm_a2019_KW25_binary_independent import gf_rank
from fmm_a1823_affine_near_block_koszul_robustness import decode
from fmm_a1776_external_anchor_stopping_sets import frame

def main():
 S,*_=frame();S=list(map(enc,S))
 Z=json.load(open('FMM-A2000-KW-A1538-aligned-localized-core-result.json'));K=[[enc([decode(w)for w in f])for f in Z[k]]for k in('core_original','core_new')]
 O=[i for i in range(len(S))if i not in set(Z['moved_old'])]
 R=[]
 D=[[basis(t[h]for t in V)for h in range(3)]for V in K]
 for i in O:
  if any(sum(bool(rem(S[i][h],B[h]))for h in range(3))>=2 for B in D):
   r0=[gf_rank([a[h]for a in K[0]])for h in range(3)]
   assert sum(gf_rank([a[h]for a in K[0]]+[S[i][h]])>r0[h]for h in range(3))>=2
   R.append(dict(I=i,proof='two-coloop'));continue
  C=[]
  for u in range(2):
   F=K[u]+[S[i]];w,J=pin(F);W,d=compact(tensor([F[x]for x in J]))
   proof=check(W,d,len(J));C.append(dict(chart=u,walk=w,rest=J,shape=d,proof=proof))
   if proof:break
  print(i,C,flush=True)
  R.append(dict(I=i,proof=C[-1]['proof'],charts=C))
 with Path('FMM-A2020-KW24-binary-single-anchor-result.json').open('x')as file:json.dump(R,file,indent=2)
 assert all(r['proof']for r in R)and len(R)==130
if __name__=='__main__':main()
